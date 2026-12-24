import FormalConjectures.ErdosProblems.«559»
import Mathlib

-- Problem: Erdos 559, variant draganic_petrova
-- Assembled from: merged reduction R3, merged R3.H2, and R3.H1 from open batch PR #294193
-- (by @Qwert-ly, adapting Gabriel Dahia's Apache-2.0 container proof).
-- Credit: @survexman (assembly)


/- A 3-regular graph is called cubic. Ramseyness passes to every subgraph of
the target. This reduction uses that fact to restrict the sparse host problem
to cubic targets, absorbing an eightfold increase in vertices in the exponent. -/

namespace OMA.R_Erdos559_erdos_559_variants_draganic_petrova_R3

open SimpleGraph Filter
open scoped Classical

/-- Sparse two-colour Ramsey hosts for cubic targets. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ k : ℕ in atTop,
    ∀ (V : Type) [Fintype V] (H : SimpleGraph V), Fintype.card V = k →
      H.IsRegularOfDegree 3 →
      ∃ (m : ℕ) (F : SimpleGraph (Fin m)),
        (F.edgeSet.ncard : ℝ) ≤ (k : ℝ) ^ (3 / 2 + δ : ℝ) ∧
        ∀ R : SimpleGraph (Fin m), R ≤ F → H.IsContained R ∨ H.IsContained (F \ R)

/-- The cubic completion obtained by taking eight copies of the vertex set. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.maxDegree ≤ 3 →
    ∃ H : SimpleGraph (Bool × Bool × Bool × Fin n),
      H.IsRegularOfDegree 3 ∧ G.IsContained H

theorem sizeRamsey_le_of_host {V W : Type*} [Fintype V] {G : SimpleGraph V}
    {H : SimpleGraph W} {k : ℕ} {F : SimpleGraph (Fin k)} (hGH : G.IsContained H)
    (hF : ∀ R : SimpleGraph (Fin k), R ≤ F →
      H.IsContained R ∨ H.IsContained (F \ R)) :
    sizeRamsey G G ≤ F.edgeSet.ncard := by
  unfold SimpleGraph.sizeRamsey
  exact Nat.sInf_le ⟨k, F, rfl, fun R hr => (hF R hr).imp hGH.trans hGH.trans⟩

theorem absorb_eight (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ((8 : ℝ) * n) ^ (3 / 2 + ε / 2 : ℝ) ≤ (n : ℝ) ^ (3 / 2 + ε : ℝ) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (ε / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < ε / 2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop ((8 : ℝ) ^ (3 / 2 + ε / 2 : ℝ)),
    eventually_ge_atTop (1 : ℕ)] with n hn hn1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.lt_of_succ_le hn1
  rw [Real.mul_rpow (by norm_num) hnpos.le]
  calc
    _ ≤ (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (3 / 2 + ε / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg hnpos.le _)
    _ = _ := by rw [← Real.rpow_add hnpos]; congr 1; ring

theorem main : H1 → H2 → type_of% @Erdos559.erdos_559.variants.draganic_petrova := by
  intro hosts complete ε hε
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hosts (ε / 2) (by linarith))
  filter_upwards [Filter.eventually_ge_atTop K, absorb_eight ε hε] with n hn hpow
  intro G hG
  obtain ⟨C, hC, hGC⟩ := complete n G hG
  have hcard : Fintype.card (Bool × Bool × Bool × Fin n) = 8 * n := by
    simp [Fintype.card_prod]
    omega
  obtain ⟨m, F, he, hF⟩ := hK (8 * n) (by omega) _ C hcard hC
  have hsmall := sizeRamsey_le_of_host hGC hF
  have hreal : (sizeRamsey G G : ℝ) ≤ F.edgeSet.ncard := by exact_mod_cast hsmall
  exact hreal.trans ((by simpa only [Nat.cast_mul, Nat.cast_ofNat] using he :
    (F.edgeSet.ncard : ℝ) ≤ (8 * (n : ℝ)) ^ (3 / 2 + ε / 2 : ℝ)).trans hpow)

end OMA.R_Erdos559_erdos_559_variants_draganic_petrova_R3

section PartH2

namespace OMA.E559aux

/-- The index cube of the eight copies. -/
abbrev B3 := Bool × Bool × Bool

/-- Flip the `j`-th coordinate. -/
def fl (j : Fin 3) (x : B3) : B3 :=
  if j = 0 then (!x.1, x.2.1, x.2.2)
  else if j = 1 then (x.1, !x.2.1, x.2.2)
  else (x.1, x.2.1, !x.2.2)

theorem fl_ne : ∀ (j : Fin 3) (x : B3), fl j x ≠ x := by decide

theorem fl_fl : ∀ (j : Fin 3) (x : B3), fl j (fl j x) = x := by decide

theorem fl_inj : ∀ (j j' : Fin 3) (x : B3), fl j x = fl j' x → j = j' := by decide

theorem card_lt : ∀ k : ℕ, k ≤ 3 →
    (Finset.univ.filter (fun j : Fin 3 => (j : ℕ) < k)).card = k := by
  intro k hk
  interval_cases k <;> decide

/-- Vertices of the completion. -/
abbrev V (n : ℕ) := Bool × Bool × Bool × Fin n

variable {n : ℕ}

def bx (p : V n) : B3 := (p.1, p.2.1, p.2.2.1)

def vx (p : V n) : Fin n := p.2.2.2

def mk (x : B3) (v : Fin n) : V n := (x.1, x.2.1, x.2.2, v)

theorem mk_eta (p : V n) : mk (bx p) (vx p) = p := rfl

/-- Eight copies of `G`; the copies of a vertex `v` are joined along the first `d v`
coordinate directions of the cube. -/
def cub (G : SimpleGraph (Fin n)) (d : Fin n → ℕ) : SimpleGraph (V n) where
  Adj p q := (bx p = bx q ∧ G.Adj (vx p) (vx q)) ∨
    (vx p = vx q ∧ ∃ j : Fin 3, (j : ℕ) < d (vx p) ∧ bx q = fl j (bx p))
  symm := ⟨by
    rintro p q (⟨h1, h2⟩ | ⟨h1, j, hj, hb⟩)
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · refine Or.inr ⟨h1.symm, j, by rw [← h1]; exact hj, ?_⟩
      rw [hb, fl_fl]⟩
  loopless := ⟨by
    rintro p (⟨_, h2⟩ | ⟨_, j, _, hb⟩)
    · exact G.irrefl h2
    · exact fl_ne j (bx p) hb.symm⟩

theorem cub_nf (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : Fin n → ℕ)
    [(cub G d).LocallyFinite] (p : V n) :
    (cub G d).neighborFinset p =
      (G.neighborFinset (vx p)).image (fun w => mk (bx p) w) ∪
      ((Finset.univ.filter (fun j : Fin 3 => (j : ℕ) < d (vx p))).image
        (fun j => mk (fl j (bx p)) (vx p))) := by
  ext q
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, j, hj, hb⟩)
    · exact Or.inl ⟨vx q, h2, (congrArg (fun x => mk x (vx q)) h1).trans (mk_eta q)⟩
    · refine Or.inr ⟨j, hj, ?_⟩
      have e : mk (fl j (bx p)) (vx p) = mk (bx q) (vx q) := by rw [← hb, h1]
      exact e.trans (mk_eta q)
  · rintro (⟨w, hw, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact Or.inl ⟨rfl, hw⟩
    · exact Or.inr ⟨rfl, j, hj, rfl⟩

theorem cub_deg (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : Fin n → ℕ)
    (hd : ∀ v, G.degree v + d v = 3) [(cub G d).LocallyFinite] (p : V n) :
    (cub G d).degree p = 3 := by
  have i1 : Function.Injective (fun w : Fin n => mk (bx p) w) :=
    fun w w' h => congrArg vx h
  have i2 : Function.Injective (fun j : Fin 3 => mk (fl j (bx p)) (vx p)) :=
    fun j j' h => fl_inj j j' (bx p) (congrArg bx h)
  have h1 : ((G.neighborFinset (vx p)).image (fun w => mk (bx p) w)).card
      = G.degree (vx p) := by
    rw [Finset.card_image_of_injective _ i1,
      SimpleGraph.card_neighborFinset_eq_degree]
  have h2 : ((Finset.univ.filter (fun j : Fin 3 => (j : ℕ) < d (vx p))).image
      (fun j => mk (fl j (bx p)) (vx p))).card = d (vx p) := by
    rw [Finset.card_image_of_injective _ i2,
      card_lt _ (by have := hd (vx p); omega)]
  have hdis : Disjoint ((G.neighborFinset (vx p)).image (fun w => mk (bx p) w))
      ((Finset.univ.filter (fun j : Fin 3 => (j : ℕ) < d (vx p))).image
        (fun j => mk (fl j (bx p)) (vx p))) := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hq1
    obtain ⟨j, _, h⟩ := Finset.mem_image.mp hq2
    exact fl_ne j (bx p) (congrArg bx h)
  rw [← SimpleGraph.card_neighborFinset_eq_degree, cub_nf, Finset.card_union_of_disjoint hdis,
    h1, h2]
  exact hd (vx p)

end OMA.E559aux

open OMA.E559aux in
theorem OMA.R_Erdos559_erdos_559_variants_draganic_petrova_R3.H2_proof : OMA.R_Erdos559_erdos_559_variants_draganic_petrova_R3.H2 := by
  classical
  intro n G hG
  have hdeg : ∀ v, G.degree v ≤ 3 := fun v => (G.degree_le_maxDegree v).trans hG
  refine ⟨cub G (fun v => 3 - G.degree v), ?_, ?_⟩
  · intro p
    exact cub_deg G _ (fun v => by have := hdeg v; omega) p
  · exact ⟨⟨⟨fun v => mk (false, false, false) v, fun h => Or.inl ⟨rfl, h⟩⟩,
      fun v w h => congrArg vx h⟩⟩

end PartH2

section PartH1

/- Copyright (c) 2026 Gabriel Dahia. All rights reserved.
   Released under the Apache License 2.0 https://www.apache.org/licenses/LICENSE-2.0
   Adapted from https://github.com/gdahia/BddDegreeSizeRamseyViaContainers/tree/2c3b7bc37760105a605a81f4d5148f55c3747e83
   and https://github.com/gdahia/HypergraphContainers/tree/979825f7a32bbda1f93d486a787abcfc6ccbe0f7
   This version combines the modules, ports them to Lean 4.33.1, replaces the
   general design theorem by affine lines, proves the finite Ramsey bound
   directly, and specializes the result to two colours and cubic graphs. -/

/-! The proof uses the container argument of Campos, Dahia, Marciano and Mota,
   Size-Ramsey for bounded-degree graphs via containers, arXiv 2612.15401.
   We use a prime block size above a finite Ramsey threshold. The blocks
   are the lines in a finite affine space. We sample whole lines so that
   every two-colouring of the resulting graph yields a monochromatic copy.
   The container estimate makes it possible to control all colourings using
   a union bound over a much smaller family of graphs. -/

/- Hypergraph weights, fingerprints, and bounds for independent random sets. -/

-- HypergraphContainers.Hypergraph.Basic
section

open Set

variable {α : Type*}

namespace Hypergraph

variable {G H K : Hypergraph α} {C I J W e : Set α} {F : Set (Set α)} {r : ℕ}

lemma finite_edgeSet (hV : V(H).Finite) : E(H).Finite :=
  hV.finite_subsets.subset edgeSet_subset_powerset_vertexSet

def IsIndep (H : Hypergraph α) (I : Set α) : Prop :=
  I ⊆ V(H) ∧ ∀ e ∈ E(H), ¬e ⊆ I

def indepSets (H : Hypergraph α) : Set (Set α) :=
  {I | H.IsIndep I}

@[simp]
lemma mem_indepSets : I ∈ H.indepSets ↔ H.IsIndep I := .rfl

lemma IsIndep.subset_vertexSet (hI : H.IsIndep I) : I ⊆ V(H) :=
  hI.1

lemma IsIndep.not_subset (hI : H.IsIndep I) (he : e ∈ E(H)) : ¬e ⊆ I :=
  hI.2 e he

lemma IsIndep.mono (hI : H.IsIndep I) (hJI : J ⊆ I) : H.IsIndep J :=
  ⟨hJI.trans hI.1, fun e he heJ ↦ hI.2 e he (heJ.trans hJI)⟩

lemma isLowerSet_indepSets (H : Hypergraph α) : IsLowerSet H.indepSets :=
  fun _ _ hJI hI ↦ IsIndep.mono hI hJI

def Covers (G H : Hypergraph α) : Prop :=
  ∀ e ∈ E(H), ∃ f ∈ E(G), f ⊆ e

lemma Covers.refl (H : Hypergraph α) : H.Covers H :=
  fun e he ↦ ⟨e, he, subset_rfl⟩

lemma Covers.trans (hGH : G.Covers H) (hHK : H.Covers K) : G.Covers K := by
  intro e he
  obtain ⟨f, hf, hfe⟩ := hHK e he
  obtain ⟨g, hg, hgf⟩ := hGH f hf
  exact ⟨g, hg, hgf.trans hfe⟩

lemma Covers.isIndep (h : G.Covers H) (hI : G.IsIndep I) (hIH : I ⊆ V(H)) : H.IsIndep I := by
  refine ⟨hIH, fun e he heI ↦ ?_⟩
  obtain ⟨f, hf, hfe⟩ := h e he
  exact hI.not_subset hf (hfe.trans heI)

instance instMax : Max (Hypergraph α) where
  max G H :=
    { vertexSet := V(G) ∪ V(H)
      edgeSet := E(G) ∪ E(H)
      subset_vertexSet_of_mem_edgeSet' := by
        rintro e (he | he)
        · exact (subset_vertexSet_of_mem_edgeSet he).trans subset_union_left
        · exact (subset_vertexSet_of_mem_edgeSet he).trans subset_union_right }

@[simp]
lemma edgeSet_sup (G H : Hypergraph α) : E(G ⊔ H) = E(G) ∪ E(H) := rfl

def induce (H : Hypergraph α) (C : Set α) : Hypergraph α where
  vertexSet := C
  edgeSet := {e ∈ E(H) | e ⊆ C}
  subset_vertexSet_of_mem_edgeSet' _ he := he.2

@[simp] lemma induce_vertexSet (H : Hypergraph α) (C : Set α) :
    V(induce H C) = C := rfl

@[simp] lemma induce_edgeSet (H : Hypergraph α) (C : Set α) :
    E(induce H C) = {e ∈ E(H) | e ⊆ C} := rfl

lemma mem_edgeSet_induce : e ∈ E(H.induce C) ↔ e ∈ E(H) ∧ e ⊆ C := .rfl

def restrict (H : Hypergraph α) (F : Set (Set α)) : Hypergraph α where
  vertexSet := V(H)
  edgeSet := E(H) ∩ F
  subset_vertexSet_of_mem_edgeSet' _ he := subset_vertexSet_of_mem_edgeSet he.1

@[simp] lemma restrict_vertexSet (H : Hypergraph α) (F : Set (Set α)) :
    V(restrict H F) = V(H) := rfl

@[simp] lemma restrict_edgeSet (H : Hypergraph α) (F : Set (Set α)) :
    E(restrict H F) = E(H) ∩ F := rfl

lemma mem_edgeSet_restrict : e ∈ E(H.restrict F) ↔ e ∈ E(H) ∧ e ∈ F := .rfl

def IsBounded (H : Hypergraph α) (r : ℕ) : Prop :=
  ∀ e ∈ E(H), e.ncard ≤ r

def sdiff (H : Hypergraph α) (W : Set α) : Hypergraph α where
  vertexSet := V(H) \ W
  edgeSet := (· \ W) '' E(H)
  subset_vertexSet_of_mem_edgeSet' := by
    rintro _ ⟨e, he, rfl⟩
    exact sdiff_subset_sdiff_left (subset_vertexSet_of_mem_edgeSet he)

@[simp] lemma sdiff_vertexSet (H : Hypergraph α) (W : Set α) :
    V(sdiff H W) = V(H) \ W := rfl

@[simp] lemma sdiff_edgeSet (H : Hypergraph α) (W : Set α) :
    E(sdiff H W) = (· \ W) '' E(H) := rfl

lemma isIndep_sdiff_iff (hW : W ⊆ V(H)) :
    (H.sdiff W).IsIndep J ↔ Disjoint J W ∧ H.IsIndep (J ∪ W) := by
  simp only [IsIndep, sdiff_vertexSet, sdiff_edgeSet, forall_mem_image, sdiff_subset_iff,
    subset_sdiff, union_subset_iff, union_comm W J]
  tauto

def minimal (H : Hypergraph α) : Hypergraph α where
  vertexSet := V(H)
  edgeSet := {e | Minimal (· ∈ E(H)) e}
  subset_vertexSet_of_mem_edgeSet' _ he := subset_vertexSet_of_mem_edgeSet he.prop

@[simp] lemma minimal_vertexSet (H : Hypergraph α) :
    V(minimal H) = V(H) := rfl

@[simp] lemma minimal_edgeSet (H : Hypergraph α) :
    E(minimal H) = {e | Minimal (· ∈ E(H)) e} := rfl

lemma exists_mem_minimal_subset (hE : E(H).Finite) (he : e ∈ E(H)) :
    ∃ f ∈ E(H.minimal), f ⊆ e := by
  obtain ⟨f, hfe, hf⟩ := hE.isPWO.exists_le_minimal he
  exact ⟨f, hf, hfe⟩

lemma covers_minimal (hE : E(H).Finite) : H.minimal.Covers H :=
  fun _ he ↦ exists_mem_minimal_subset hE he

lemma Covers.minimal (H : Hypergraph α) : H.Covers H.minimal :=
  fun e he ↦ ⟨e, he.prop, subset_rfl⟩

lemma isIndep_minimal_iff (hE : E(H).Finite) : H.minimal.IsIndep I ↔ H.IsIndep I :=
  ⟨fun hI ↦ (covers_minimal hE).isIndep hI hI.subset_vertexSet,
    fun hI ↦ (Covers.minimal H).isIndep hI hI.subset_vertexSet⟩

end Hypergraph
end

-- HypergraphContainers.Hypergraph.Weight
section

open Set

namespace Hypergraph

variable {α : Type*} {G H : Hypergraph α} {q : ℝ} {r : ℕ}

noncomputable def weight (G : Hypergraph α) (q : ℝ) : ℝ :=
  ∑ᶠ e ∈ E(G), q ^ e.ncard

@[simp]
lemma weight_bot (q : ℝ) : (⊥ : Hypergraph α).weight q = 0 := by
  simp [weight]

lemma weight_sup_le (hG : E(G).Finite) (hH : E(H).Finite) (hq : 0 ≤ q) :
    (G ⊔ H).weight q ≤ G.weight q + H.weight q := by
  rw [weight, weight, weight, edgeSet_sup, ← finsum_mem_union_inter hG hH]
  exact le_add_of_nonneg_right (finsum_nonneg fun _ ↦ finsum_nonneg fun _ ↦ pow_nonneg hq _)

def slice (G : Hypergraph α) (r : ℕ) : Hypergraph α :=
  G.restrict {e | e.ncard = r}

lemma mem_edgeSet_slice {e : Set α} : e ∈ E(G.slice r) ↔ e ∈ E(G) ∧ e.ncard = r := .rfl

lemma sum_weight_slice (hG : E(G).Finite) {t : Finset ℕ} (ht : ∀ e ∈ E(G), e.ncard ∈ t)
    (q : ℝ) : ∑ r ∈ t, (G.slice r).weight q = G.weight q := by
  classical
  simp_rw [weight, slice, restrict_edgeSet, finsum_mem_eq_finite_toFinset_sum _ hG,
    finsum_mem_eq_finite_toFinset_sum _ (hG.inter_of_left _)]
  rw [← Finset.sum_fiberwise_of_maps_to (g := ncard) fun e he ↦ ht e (hG.mem_toFinset.1 he)]
  congr with r
  congr
  ext e
  simp

end Hypergraph
end

-- HypergraphContainers.Hypergraph.Image
section

open Set

namespace Hypergraph

variable {α β : Type*} {φ : β → α} {G H : Hypergraph β} {C J L : Set β}

def comap (φ : β → α) (H : Hypergraph α) : Hypergraph β where
  vertexSet := φ ⁻¹' V(H)
  edgeSet := {e | φ '' e ∈ E(H)}
  subset_vertexSet_of_mem_edgeSet' _ he := image_subset_iff.1 (subset_vertexSet_of_mem_edgeSet he)

@[simp] lemma comap_vertexSet (φ : β → α) (H : Hypergraph α) :
    V(comap φ H) = φ ⁻¹' V(H) := rfl

@[simp] lemma comap_edgeSet (φ : β → α) (H : Hypergraph α) :
    E(comap φ H) = {e | φ '' e ∈ E(H)} := rfl

lemma image_comap_val (H : Hypergraph α) : (H.comap ((↑) : V(H) → α)).image (↑) = H := by
  ext e
  · simp
  · constructor
    · rintro ⟨e', he', rfl⟩
      exact he'
    · intro he
      have hee : ((↑) : V(H) → α) '' ((↑) ⁻¹' e) = e := by
        rw [Subtype.image_preimage_coe, inter_eq_right.2 (subset_vertexSet_of_mem_edgeSet he)]
      exact ⟨(↑) ⁻¹' e, by rwa [comap_edgeSet, mem_ofPred_eq, hee], hee⟩

lemma ncard_vertexSet_comap_val (H : Hypergraph α) :
    V(H.comap ((↑) : V(H) → α)).ncard = V(H).ncard := by
  rw [← ncard_image_of_injective _ Subtype.val_injective, ← Hypergraph.image_vertexSet,
    image_comap_val]

lemma isIndep_image_iff (hφ : φ.Injective) : (G.image φ).IsIndep (φ '' J) ↔ G.IsIndep J := by
  simp only [IsIndep, Hypergraph.image_vertexSet, Hypergraph.image_edgeSet, forall_mem_image,
    image_subset_image_iff hφ]

lemma indepSets_image (hφ : φ.Injective) : (G.image φ).indepSets = image φ '' G.indepSets := by
  ext I
  refine ⟨fun hI ↦ ⟨φ ⁻¹' I, ?_, ?_⟩, ?_⟩
  · rw [mem_indepSets, ← isIndep_image_iff hφ,
      image_preimage_eq_of_subset (hI.1.trans (image_subset_range φ V(G)))]
    exact hI
  · exact image_preimage_eq_of_subset (hI.1.trans (image_subset_range φ V(G)))
  · rintro ⟨J, hJ, rfl⟩
    exact (isIndep_image_iff hφ).2 hJ

lemma Covers.image (h : G.Covers H) (φ : β → α) : (G.image φ).Covers (H.image φ) := by
  rintro _ ⟨e, he, rfl⟩
  obtain ⟨f, hf, hfe⟩ := h e he
  exact ⟨φ '' f, ⟨f, hf, rfl⟩, image_mono hfe⟩

lemma image_induce (hφ : φ.Injective) (H : Hypergraph β) (C : Set β) :
    (H.induce C).image φ = (H.image φ).induce (φ '' C) := by
  ext e
  · simp
  · simp only [Hypergraph.image_edgeSet, induce_edgeSet, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨e', ⟨he', he'C⟩, rfl⟩
      exact ⟨⟨e', he', rfl⟩, image_mono he'C⟩
    · rintro ⟨⟨e', he', rfl⟩, he'C⟩
      exact ⟨e', ⟨he', (image_subset_image_iff hφ).1 he'C⟩, rfl⟩

lemma weight_image (hφ : φ.Injective) (G : Hypergraph β) (q : ℝ) :
    (G.image φ).weight q = G.weight q := by
  rw [weight, weight, Hypergraph.image_edgeSet, finsum_mem_image hφ.image_injective.injOn]
  simp [ncard_image_of_injective _ hφ]

lemma finsum_mem_isIndep_image {M : Type*} [AddCommMonoid M] (hφ : φ.Injective) (L : Set β)
    (F : ℕ → ℕ → M) :
    ∑ᶠ J ∈ {J | (G.image φ).IsIndep J ∧ φ '' L ⊆ J}, F J.ncard (V(G.image φ) \ J).ncard =
      ∑ᶠ J ∈ {J | G.IsIndep J ∧ L ⊆ J}, F J.ncard (V(G) \ J).ncard := by
  have h : {J | (G.image φ).IsIndep J ∧ φ '' L ⊆ J} = image φ '' {J | G.IsIndep J ∧ L ⊆ J} := by
    ext I
    refine ⟨fun ⟨hI, hLI⟩ ↦ ?_, ?_⟩
    · rw [← mem_indepSets, indepSets_image hφ] at hI
      obtain ⟨J, hJ, rfl⟩ := hI
      exact ⟨J, ⟨hJ, (image_subset_image_iff hφ).1 hLI⟩, rfl⟩
    · rintro ⟨J, ⟨hJ, hLJ⟩, rfl⟩
      exact ⟨(isIndep_image_iff hφ).2 hJ, image_mono hLJ⟩
  rw [h, finsum_mem_image hφ.image_injective.injOn]
  simp [← image_sdiff hφ, ncard_image_of_injective _ hφ]

end Hypergraph
end

/- For an independent set I, the fingerprint S is a small subset of I.
   The corresponding container depends only on S and contains all of I.
   Later, I will be the edge set of a graph avoiding the target. -/

-- HypergraphContainers.Container.Basic
section

open Set

namespace Hypergraph

variable {α β : Type*} {H : Hypergraph α} {I : Set α}

structure FingerprintCollection (H : Hypergraph α) where
  
  fingerprints : Set (Set α)
  
  fingerprint : Set α → Set α
  
  fingerprint_subset_vertexSet : ∀ S ∈ fingerprints, S ⊆ V(H)
  
  fingerprint_mem : ∀ I, H.IsIndep I → fingerprint I ∈ fingerprints
  
  fingerprint_subset : ∀ I, H.IsIndep I → fingerprint I ⊆ I

structure ContainerFingerprintFamily (H : Hypergraph α) extends FingerprintCollection H where
  
  container : Set α → Set α
  
  container_subset_vertexSet : ∀ S ∈ fingerprints, container S ⊆ V(H)
  
  subset_container : ∀ I, H.IsIndep I → I ⊆ container (fingerprint I)

namespace ContainerFingerprintFamily

lemma sandwich (F : ContainerFingerprintFamily H) (hI : H.IsIndep I) :
    F.fingerprint I ⊆ I ∧ I ⊆ F.container (F.fingerprint I) :=
  ⟨F.fingerprint_subset I hI, F.subset_container I hI⟩

end ContainerFingerprintFamily

lemma exists_containerFingerprintFamily_iff (P : Set α → Set α → Prop) :
    (∃ F : ContainerFingerprintFamily H, ∀ S ∈ F.fingerprints, P S (F.container S)) ↔
      ∃ (𝒮 : Set (Set α)) (g f : Set α → Set α),
        (∀ I, H.IsIndep I → g I ∈ 𝒮 ∧ g I ⊆ I ∧ I ⊆ f (g I)) ∧
        ∀ S ∈ 𝒮, S ⊆ V(H) ∧ f S ⊆ V(H) ∧ P S (f S) := by
  refine ⟨fun ⟨F, hF⟩ ↦ ⟨F.fingerprints, F.fingerprint, F.container,
    fun I hI ↦ ⟨F.fingerprint_mem I hI, F.sandwich hI⟩,
    fun S hS ↦ ⟨F.fingerprint_subset_vertexSet S hS, F.container_subset_vertexSet S hS, hF S hS⟩⟩,
    fun ⟨𝒮, g, f, hg, hf⟩ ↦ ⟨{ fingerprints := 𝒮
                               fingerprint := g
                               fingerprint_subset_vertexSet S hS := (hf S hS).1
                               fingerprint_mem I hI := (hg I hI).1
                               fingerprint_subset I hI := (hg I hI).2.1
                               container := f
                               container_subset_vertexSet S hS := (hf S hS).2.1
                               subset_container I hI := (hg I hI).2.2 },
      fun S hS ↦ (hf S hS).2.2⟩⟩

lemma exists_fingerprints_image {φ : β → α} (hφ : Function.Injective φ) {H : Hypergraph β}
    {P : Set β → Set β → Prop} {Q : Set α → Set α → Prop}
    (hPQ : ∀ S C, S ⊆ V(H) → C ⊆ V(H) → P S C → Q (φ '' S) (φ '' C))
    (h : ∃ (𝒮 : Set (Set β)) (g f : Set β → Set β),
      (∀ I, H.IsIndep I → g I ∈ 𝒮 ∧ g I ⊆ I ∧ I ⊆ f (g I)) ∧
      ∀ S ∈ 𝒮, S ⊆ V(H) ∧ f S ⊆ V(H) ∧ P S (f S)) :
    ∃ (𝒮 : Set (Set α)) (g f : Set α → Set α),
      (∀ I, (H.image φ).IsIndep I → g I ∈ 𝒮 ∧ g I ⊆ I ∧ I ⊆ f (g I)) ∧
      ∀ S ∈ 𝒮, S ⊆ V(H.image φ) ∧ f S ⊆ V(H.image φ) ∧ Q S (f S) := by
  obtain ⟨𝒮, g, f, hg, hf⟩ := h
  refine ⟨image φ '' 𝒮, fun I ↦ φ '' g (φ ⁻¹' I), fun S ↦ φ '' f (φ ⁻¹' S), fun I hI ↦ ?_, ?_⟩
  · have hIφ : φ '' (φ ⁻¹' I) = I :=
      image_preimage_eq_of_subset (hI.subset_vertexSet.trans (image_subset_range _ _))
    have hI' : H.IsIndep (φ ⁻¹' I) := by
      refine ⟨by simpa [← image_subset_image_iff hφ, hIφ] using hI.subset_vertexSet,
        fun e he heI ↦ hI.not_subset ⟨e, he, rfl⟩ ?_⟩
      rw [← hIφ]
      exact image_mono heI
    obtain ⟨hgI, hgsub, hsubf⟩ := hg _ hI'
    refine ⟨mem_image_of_mem _ hgI, (image_mono hgsub).trans hIφ.subset, ?_⟩
    dsimp only
    rw [preimage_image_eq _ hφ]
    exact hIφ.symm.subset.trans (image_mono hsubf)
  · rintro _ ⟨S, hS, rfl⟩
    obtain ⟨hSV, hfV, hP⟩ := hf S hS
    dsimp only
    rw [preimage_image_eq _ hφ]
    exact ⟨image_mono hSV, image_mono hfV, hPQ S (f S) hSV hfV hP⟩

lemma exists_fingerprints_containers_cover_of_comap {H : Hypergraph α} {b c q : ℝ}
    {R : Set V(H) → Prop} {R' : Set α → Prop} (hR : ∀ e, R e → R' ((↑) '' e))
    (h : ∃ (𝒮 : Set (Set V(H))) (g f : Set V(H) → Set V(H)),
      (∀ I, (H.comap (↑)).IsIndep I → g I ∈ 𝒮 ∧ g I ⊆ I ∧ I ⊆ f (g I)) ∧
      ∀ S ∈ 𝒮, S ⊆ V(H.comap (↑)) ∧ f S ⊆ V(H.comap (↑)) ∧ S.ncard ≤ b ∧
        ∃ G : Hypergraph V(H), V(G) = f S ∧ (∀ e ∈ E(G), R e) ∧
          G.Covers ((H.comap (↑)).induce (f S)) ∧ G.weight q ≤ c * (f S).ncard) :
    ∃ (𝒮 : Set (Set α)) (g f : Set α → Set α),
      (∀ I, H.IsIndep I → g I ∈ 𝒮 ∧ g I ⊆ I ∧ I ⊆ f (g I)) ∧
      ∀ S ∈ 𝒮, S ⊆ V(H) ∧ f S ⊆ V(H) ∧ S.ncard ≤ b ∧
        ∃ G : Hypergraph α, V(G) = f S ∧ (∀ e ∈ E(G), R' e) ∧ G.Covers (H.induce (f S)) ∧
          G.weight q ≤ c * (f S).ncard := by
  have key := exists_fingerprints_image Subtype.val_injective
    (P := fun S C ↦ S.ncard ≤ b ∧ ∃ G : Hypergraph V(H), V(G) = C ∧ (∀ e ∈ E(G), R e) ∧
      G.Covers ((H.comap (↑)).induce C) ∧ G.weight q ≤ c * C.ncard)
    (Q := fun S C ↦ S.ncard ≤ b ∧ ∃ G : Hypergraph α, V(G) = C ∧ (∀ e ∈ E(G), R' e) ∧
      G.Covers (H.induce C) ∧ G.weight q ≤ c * C.ncard) ?_ h
  · rwa [image_comap_val] at key
  · intro S C _ _ ⟨hS, G, hGV, hGR, hGcov, hGw⟩
    have hcov := hGcov.image ((↑) : V(H) → α)
    rw [image_induce Subtype.val_injective, image_comap_val] at hcov
    refine ⟨by rwa [ncard_image_of_injective _ Subtype.val_injective], G.image (↑),
      by rw [Hypergraph.image_vertexSet, hGV], ?_, hcov, ?_⟩
    · rintro _ ⟨e, he, rfl⟩
      exact hR e (hGR e he)
    · rwa [weight_image Subtype.val_injective, ncard_image_of_injective _ Subtype.val_injective]

end Hypergraph
end

-- HypergraphContainers.Probability.Distributions.SetBernoulli
section

open MeasureTheory Measure Set unitInterval

namespace ProbabilityTheory

variable {ι : Type*}

lemma map_mem_setBernoulli (u : Set ι) (p : I) (i : ι) :
    setBer(u, p).map (fun s ↦ i ∈ s) = Ber(i ∈ u, False, p) := by
  rw [setBernoulli_eq_map, Measure.map_map (by fun_prop) (by fun_prop)]
  exact infinitePi_map_eval _ i

lemma setBernoulli_real_setOf_mem {u : Set ι} {v : ι} (hv : v ∈ u) (p : I) :
    setBer(u, p).real {J | v ∈ J} = p := by
  rw [(by ext; simp : {J : Set ι | v ∈ J} = (fun J ↦ v ∈ J) ⁻¹' {True}),
    ← map_measureReal_apply (by fun_prop) .of_discrete, map_mem_setBernoulli,
    bernoulliMeasure_real_apply_of_mem_of_notMem _ .of_discrete (by simpa) (by simp)]

lemma finite_sep_subset {u : Set ι} (hu : u.Finite) (𝓐 : Set (Set ι)) :
    {J ∈ 𝓐 | J ⊆ u}.Finite :=
  hu.finite_subsets.subset fun _ ↦ And.right

variable [Countable ι] {u w J K L T W : Set ι} {𝓐 𝓑 : Set (Set ι)} {p : I}

@[simp]
lemma setBernoulli_real_singleton_of_not_subset (p : I) (hJ : ¬J ⊆ u) :
    setBer(u, p).real {J} = 0 := by
  simp [measureReal_def, setBernoulli_singleton_of_not_subset p hJ]

lemma subset_of_setBernoulli_real_singleton_ne_zero (hJ : setBer(u, p).real {J} ≠ 0) : J ⊆ u := by
  by_contra hJu
  simp [hJu] at hJ

lemma setBernoulli_real_congr (h : ∀ J ⊆ u, J ∈ 𝓐 ↔ J ∈ 𝓑) :
    setBer(u, p).real 𝓐 = setBer(u, p).real 𝓑 := by
  rw [measureReal_def, measureReal_def, setBernoulli_apply_eq_apply_subsets,
    setBernoulli_apply_eq_apply_subsets u p 𝓑]
  congr 2
  ext J
  grind

lemma setBernoulli_real_mono (h : ∀ J ⊆ u, J ∈ 𝓐 → J ∈ 𝓑) :
    setBer(u, p).real 𝓐 ≤ setBer(u, p).real 𝓑 := by
  rw [setBernoulli_real_congr (𝓑 := {J ∈ 𝓐 | J ⊆ u}) (by grind)]
  exact measureReal_mono fun J ⟨hJ, hJu⟩ ↦ h J hJu hJ

@[simp]
lemma setBernoulli_real_setOf_subset_self (u : Set ι) (p : I) :
    setBer(u, p).real {J | J ⊆ u} = 1 := by
  rw [setBernoulli_real_congr (𝓑 := univ) (by simp)]
  simp

lemma setBernoulli_real_compl (hu : u.Finite) (p : I) (𝓐 : Set (Set ι)) :
    setBer(u, p).real 𝓐ᶜ = 1 - setBer(u, p).real 𝓐 := by
  rw [setBernoulli_real_congr (𝓐 := 𝓐) (𝓑 := {J ∈ 𝓐 | J ⊆ u}) (by grind),
    setBernoulli_real_congr (𝓑 := {J ∈ 𝓐 | J ⊆ u}ᶜ) (by grind),
    probReal_compl_eq_one_sub (finite_sep_subset hu 𝓐).measurableSet]

lemma setBernoulli_real_inter_add_sdiff (hu : u.Finite) (p : I) (𝓐 𝓑 : Set (Set ι)) :
    setBer(u, p).real (𝓐 ∩ 𝓑) + setBer(u, p).real (𝓐 \ 𝓑) = setBer(u, p).real 𝓐 := by
  rw [setBernoulli_real_congr (𝓐 := 𝓐 ∩ 𝓑) (𝓑 := 𝓐 ∩ {J ∈ 𝓑 | J ⊆ u}) (by grind),
    setBernoulli_real_congr (𝓐 := 𝓐 \ 𝓑) (𝓑 := 𝓐 \ {J ∈ 𝓑 | J ⊆ u}) (by grind),
    measureReal_inter_add_sdiff (finite_sep_subset hu 𝓑).measurableSet]

lemma setBernoulli_real_eq_finsum (hu : u.Finite) (p : I) (𝓐 : Set (Set ι)) :
    setBer(u, p).real 𝓐 = ∑ᶠ J ∈ 𝓐, setBer(u, p).real {J} := by
  rw [setBernoulli_real_congr (𝓑 := {J ∈ 𝓐 | J ⊆ u}) (by grind),
    ← (finite_sep_subset hu 𝓐).coe_toFinset, ← sum_measureReal_singleton,
    ← finsum_mem_coe_finset, (finite_sep_subset hu 𝓐).coe_toFinset]
  refine finsum_mem_inter_support_eq' _ _ _ fun J hJ ↦ ?_
  simp [subset_of_setBernoulli_real_singleton_ne_zero hJ]

lemma setBernoulli_real_eq_finsum_pow (hu : u.Finite) (p : I) (𝓐 : Set (Set ι)) :
    setBer(u, p).real 𝓐 =
      ∑ᶠ J ∈ {J ∈ 𝓐 | J ⊆ u}, (p : ℝ) ^ J.ncard * (1 - p) ^ (u \ J).ncard := by
  rw [setBernoulli_real_congr (𝓑 := {J ∈ 𝓐 | J ⊆ u}) (by grind), setBernoulli_real_eq_finsum hu]
  exact finsum_mem_congr rfl fun J ⟨_, hJ⟩ ↦ setBernoulli_real_singleton p hJ hu

lemma setBernoulli_real_eq_finsum_pow_of_subset (hu : u.Finite) (h𝓐 : ∀ J ∈ 𝓐, J ⊆ u) (p : I) :
    setBer(u, p).real 𝓐 = ∑ᶠ J ∈ 𝓐, (p : ℝ) ^ J.ncard * (1 - p) ^ (u \ J).ncard := by
  rw [setBernoulli_real_eq_finsum_pow hu, sep_eq_self_iff_mem_true.2 h𝓐]

lemma setBernoulli_real_singleton_eq_pow_mul (hu : u.Finite) (hwu : w ⊆ u) (hJw : J ⊆ w)
    (p : I) :
    setBer(u, p).real {J} = (1 - p) ^ (u \ w).ncard * setBer(w, p).real {J} := by
  rw [setBernoulli_real_singleton p (hJw.trans hwu) hu, setBernoulli_real_singleton p hJw
    (hu.subset hwu), (by grind : u \ J = (u \ w) ∪ (w \ J)),
    ncard_union_eq (by grind) (hu.sdiff) ((hu.subset hwu).sdiff), pow_add]
  ring

lemma setBernoulli_real_eq_pow_mul (hu : u.Finite) (hwu : w ⊆ u) (h𝓐 : ∀ J ∈ 𝓐, J ⊆ w) (p : I) :
    setBer(u, p).real 𝓐 = (1 - p) ^ (u \ w).ncard * setBer(w, p).real 𝓐 := by
  rw [setBernoulli_real_eq_finsum hu, setBernoulli_real_eq_finsum (hu.subset hwu), mul_finsum_mem]
  exact finsum_mem_congr rfl fun J hJ ↦ setBernoulli_real_singleton_eq_pow_mul hu hwu (h𝓐 J hJ) p

lemma setBernoulli_real_setOf_subset (hu : u.Finite) (hwu : w ⊆ u) (p : I) :
    setBer(u, p).real {J | J ⊆ w} = (1 - p) ^ (u \ w).ncard := by
  simp [setBernoulli_real_eq_pow_mul (𝓐 := {J | J ⊆ w}) hu hwu (fun _ ↦ id) p]

lemma setBernoulli_real_singleton_union (hu : u.Finite) (hL : L ⊆ u) (hKL : Disjoint K L)
    (p : I) :
    setBer(u, p).real {K ∪ L} = p ^ L.ncard * setBer(u \ L, p).real {K} := by
  by_cases hK : K ⊆ u \ L
  · rw [setBernoulli_real_singleton p (union_subset (hK.trans sdiff_subset) hL) hu,
      setBernoulli_real_singleton p hK hu.sdiff, ncard_union_eq hKL (hu.subset (hK.trans
      sdiff_subset)) (hu.subset hL), sdiff_sdiff, union_comm L, pow_add]
    ring
  · have hKL' : ¬K ∪ L ⊆ u := fun h ↦ hK (subset_sdiff.2 ⟨subset_union_left.trans h, hKL⟩)
    simp [hK, hKL']

lemma setBernoulli_real_sep_subset_eq_pow_mul (hu : u.Finite) (hL : L ⊆ u) (p : I)
    (𝓐 : Set (Set ι)) :
    setBer(u, p).real {J ∈ 𝓐 | L ⊆ J} = p ^ L.ncard * setBer(u \ L, p).real {K | K ∪ L ∈ 𝓐} := by
  have himage : {J ∈ 𝓐 | L ⊆ J} = (· ∪ L) '' {K | K ∪ L ∈ 𝓐 ∧ Disjoint K L} := by
    ext J
    constructor
    · rintro ⟨hJ, hLJ⟩
      refine ⟨J \ L, ⟨?_, disjoint_sdiff_left⟩, sdiff_union_of_subset hLJ⟩
      simpa [sdiff_union_of_subset hLJ] using hJ
    · rintro ⟨K, ⟨hK, -⟩, rfl⟩
      exact ⟨hK, subset_union_right⟩
  rw [setBernoulli_real_eq_finsum hu, setBernoulli_real_eq_finsum hu.sdiff, mul_finsum_mem,
    himage, finsum_mem_image fun K hK K' hK' h ↦ by
      simpa [hK.2.sdiff_eq_left, hK'.2.sdiff_eq_left] using congr(($h) \ L),
    finsum_mem_congr rfl fun _ (hK : _ ∈ {K | K ∪ L ∈ 𝓐 ∧ Disjoint K L}) ↦
      setBernoulli_real_singleton_union hu hL hK.2 p]
  refine finsum_mem_inter_support_eq' _ _ _ fun K hK ↦ ?_
  simp [subset_sdiff.1 (subset_of_setBernoulli_real_singleton_ne_zero (right_ne_zero_of_mul hK))]

lemma setBernoulli_real_singleton_mul_pow (hu : u.Finite) (hTu : T ⊆ u) (h : Disjoint T W)
    (p : I) :
    setBer(u, p).real {W} * p ^ T.ncard = setBer(u, p).real {W ∪ T} * (1 - p) ^ T.ncard := by
  rw [setBernoulli_real_singleton_union hu hTu h.symm]
  by_cases hW : W ⊆ u
  · rw [setBernoulli_real_singleton_eq_pow_mul hu sdiff_subset (subset_sdiff.2 ⟨hW, h.symm⟩),
      sdiff_sdiff_cancel_left hTu]
    ring
  · have hW' : ¬W ⊆ u \ T := fun h ↦ hW (h.trans sdiff_subset)
    simp [hW, hW']

end ProbabilityTheory
end

-- HypergraphContainers.Analysis.Convex.SpecificFunctions.Basic
section

lemma mul_le_mul_of_mul_log_one_sub_le_mul_log_one_sub {p δ x y : ℝ} (hp : 0 < p) (hpδ : p ≤ δ)
    (hδ : δ < 1) (hx : 0 ≤ x) (h : x * Real.log (1 - p) ≤ y * Real.log (1 - δ)) :
    δ * y ≤ p * x := by
  have hδ₀ : 0 < δ := hp.trans_le hpδ
  have hbern : (1 - δ) ^ (p / δ) ≤ 1 - p := by
    simpa [div_mul_cancel₀ _ hδ₀.ne', ← sub_eq_add_neg] using
      rpow_one_add_le_one_add_mul_self (s := -δ) (by linarith) (by positivity)
        ((div_le_one hδ₀).2 hpδ)
  have hlog : p / δ * Real.log (1 - δ) ≤ Real.log (1 - p) := by
    rw [← Real.log_rpow (by linarith)]
    exact Real.log_le_log (by positivity) hbern
  grw [← hlog] at h
  have hy : y ≤ x * (p / δ) := by
    rw [← mul_le_mul_right_of_neg (Real.log_neg (by linarith : 0 < 1 - δ) (by linarith))]
    linarith
  rw [mul_div_assoc', le_div_iff₀ hδ₀] at hy
  linarith
end

-- HypergraphContainers.Probability.Distributions.SetBernoulli.Entropy
section

open MeasureTheory ProbabilityTheory Set

lemma mul_binEntropy_le {p u : ℝ} (hu₀ : 0 ≤ u) (hup : u ≤ p) (hp₁ : p ≤ 1) :
    u * Real.binEntropy p ≤ p * Real.binEntropy u := by
  rcases hu₀.eq_or_lt with rfl | hu
  · simp
  have hp : 0 < p := hu.trans_le hup
  have h := Real.strictConcave_binEntropy.concaveOn.2 (left_mem_Icc.2 zero_le_one) ⟨hp.le, hp₁⟩
    (sub_nonneg.2 ((div_le_one hp).2 hup)) (div_nonneg hu₀ hp.le) (sub_add_cancel 1 (u / p))
  simp only [smul_eq_mul, Real.binEntropy_zero, mul_zero, zero_add, div_mul_cancel₀ u hp.ne'] at h
  rwa [div_mul_eq_mul_div, div_le_iff₀ hp, mul_comm _ p] at h

lemma negMulLog_add_negMulLog {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.negMulLog a + Real.negMulLog b =
      Real.negMulLog (a + b) + (a + b) * Real.binEntropy (b / (a + b)) := by
  rcases (add_nonneg ha hb).eq_or_lt with h | h
  · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := ⟨by linarith, by linarith⟩
    simp
  have ha' := Real.negMulLog_mul (a + b) (a / (a + b))
  have hb' := Real.negMulLog_mul (a + b) (b / (a + b))
  rw [mul_div_cancel₀ _ h.ne'] at ha' hb'
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, one_sub_div h.ne', add_sub_cancel_right]
  linear_combination ha' + hb' +
    Real.negMulLog (a + b) * (by field_simp : a / (a + b) + b / (a + b) = 1)

lemma mul_binEntropy_le_mul_binEntropy_div {p Z₀ Z₁ : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hZ₁ : 0 ≤ Z₁) (hZ : Z₁ ≤ Z₀) :
    p * Z₁ * Real.binEntropy p ≤
      ((1 - p) * Z₀ + p * Z₁) * (p * Real.binEntropy (p * Z₁ / ((1 - p) * Z₀ + p * Z₁))) := by
  have hs : 0 ≤ (1 - p) * Z₀ + p * Z₁ := by nlinarith
  have hu : p * Z₁ ≤ p * ((1 - p) * Z₀ + p * Z₁) := by
    nlinarith [mul_nonneg (mul_nonneg hp₀ (sub_nonneg.2 hp₁)) (sub_nonneg.2 hZ)]
  have h := mul_le_mul_of_nonneg_left (mul_binEntropy_le (div_nonneg (mul_nonneg hp₀ hZ₁) hs)
    (div_le_of_le_mul₀ hs hp₀ hu) hp₁) hs
  rwa [← mul_assoc, mul_div_cancel_of_imp' fun h ↦ by nlinarith] at h

lemma mul_log_one_sub_le_mul_log_add {p n Z₀ Z₁ M₀ M₁ : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hZ₁ : 0 ≤ Z₁) (hZ : Z₁ ≤ Z₀)
    (h₀ : (n * (p * Z₀) - M₀) * Real.log (1 - p) ≤ p * Z₀ * Real.log Z₀)
    (h₁ : (n * (p * Z₁) - M₁) * Real.log (1 - p) ≤ p * Z₁ * Real.log Z₁) :
    ((n + 1) * (p * ((1 - p) * Z₀ + p * Z₁)) - ((1 - p) * M₀ + p * (M₁ + Z₁))) *
        Real.log (1 - p) ≤
      p * ((1 - p) * Z₀ + p * Z₁) * Real.log ((1 - p) * Z₀ + p * Z₁) := by
  have hI := negMulLog_add_negMulLog (mul_nonneg (sub_nonneg.2 hp₁) (hZ₁.trans hZ))
    (mul_nonneg hp₀ hZ₁)
  have hA := Real.negMulLog_mul (1 - p) Z₀
  have hB := Real.negMulLog_mul p Z₁
  have hH := Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub p
  simp only [Real.negMulLog] at hI hA hB hH
  linear_combination mul_le_mul_of_nonneg_left h₀ (sub_nonneg.2 hp₁) +
    mul_le_mul_of_nonneg_left h₁ hp₀ + mul_binEntropy_le_mul_binEntropy_div hp₀ hp₁ hZ₁ hZ -
    p * hI + p * hA + p * hB - p * Z₁ * hH

namespace ProbabilityTheory

variable {ι : Type*} [Countable ι] {w : Set ι} {v : ι}

lemma setBernoulli_real_insert (hw : w.Finite) (hv : v ∉ w) (p : unitInterval)
    (𝓐 : Set (Set ι)) :
    setBer(insert v w, p).real 𝓐 =
      (1 - p) * setBer(w, p).real 𝓐 + p * setBer(w, p).real {K | insert v K ∈ 𝓐} := by
  rw [← setBernoulli_real_inter_add_sdiff (hw.insert v) p 𝓐 {J | v ∈ J},
    (by ext; simp : 𝓐 ∩ {J | v ∈ J} = {J ∈ 𝓐 | {v} ⊆ J}),
    setBernoulli_real_sep_subset_eq_pow_mul (hw.insert v) (singleton_subset_iff.2 (mem_insert v w)),
    insert_sdiff_self_of_notMem hv,
    setBernoulli_real_congr (u := insert v w) (𝓑 := {J ∈ 𝓐 | J ⊆ w}) fun J hJ ↦ by grind,
    setBernoulli_real_eq_pow_mul (hw.insert v) (subset_insert v w) (𝓐 := {J ∈ 𝓐 | J ⊆ w})
      (fun _ hJ ↦ hJ.2),
    insert_sdiff_eq_singleton hv,
    setBernoulli_real_congr (u := w) (𝓐 := {J ∈ 𝓐 | J ⊆ w}) (𝓑 := 𝓐) fun J hJ ↦ by grind]
  simp [union_singleton, add_comm]

lemma finsum_setBernoulli_real_insert (hw : w.Finite) (hv : v ∉ w) (p : unitInterval)
    (𝓘 : Set (Set ι)) :
    ∑ᶠ x ∈ insert v w, setBer(insert v w, p).real {J ∈ 𝓘 | x ∈ J} =
      (1 - p) * ∑ᶠ x ∈ w, setBer(w, p).real {J ∈ 𝓘 | x ∈ J} +
        p * (∑ᶠ x ∈ w, setBer(w, p).real {J ∈ {K | insert v K ∈ 𝓘} | x ∈ J} +
          setBer(w, p).real {K | insert v K ∈ 𝓘}) := by
  rw [finsum_mem_insert _ hv hw, finsum_mem_congr rfl fun x _ ↦ setBernoulli_real_insert hw hv p _,
    finsum_mem_add_distrib hw, ← mul_finsum_mem, ← mul_finsum_mem, setBernoulli_real_insert hw hv,
    setBernoulli_real_congr (u := w) (𝓐 := {J ∈ 𝓘 | v ∈ J}) (𝓑 := ∅) fun J hJ ↦ by grind,
    finsum_mem_congr rfl fun x _ ↦ setBernoulli_real_congr (u := w)
      (𝓐 := {K | insert v K ∈ {J ∈ 𝓘 | x ∈ J}}) (𝓑 := {J ∈ {K | insert v K ∈ 𝓘} | x ∈ J})
      fun K _ ↦ by grind]
  simp
  ring

theorem mul_log_one_sub_le_mul_log_setBernoulli_real {u : Set ι} (hu : u.Finite)
    {𝓘 : Set (Set ι)} (h𝓘 : IsLowerSet 𝓘) (p : unitInterval) :
    (u.ncard * ((p : ℝ) * setBer(u, p).real 𝓘) - ∑ᶠ v ∈ u, setBer(u, p).real {J ∈ 𝓘 | v ∈ J}) *
        Real.log (1 - p) ≤
      p * setBer(u, p).real 𝓘 * Real.log (setBer(u, p).real 𝓘) := by
  induction u, hu using Set.Finite.induction_on generalizing 𝓘 with
  | empty =>
    rw [setBernoulli_real_congr (𝓑 := {_J | ∅ ∈ 𝓘}) fun J hJ ↦ by simp [subset_empty_iff.1 hJ]]
    by_cases h : ∅ ∈ 𝓘 <;> simp [h]
  | @insert v w hv hw ih =>
    rw [finsum_setBernoulli_real_insert hw hv, setBernoulli_real_insert hw hv,
      ncard_insert_of_notMem hv hw]
    push_cast
    exact mul_log_one_sub_le_mul_log_add p.2.1 p.2.2 measureReal_nonneg
      (setBernoulli_real_mono fun K _ hK ↦ h𝓘 (subset_insert v K) hK) (ih h𝓘)
      (ih fun _ _ hKK' hK ↦ h𝓘 (insert_subset_insert hKK') hK)

end ProbabilityTheory

end

-- HypergraphContainers.Probability.Distributions.SetBernoulli.Harris
section

open MeasureTheory Set unitInterval

namespace ProbabilityTheory

variable {ι : Type*} {u : Set ι} {𝓐 𝓑 : Set (Set ι)}

lemma finsum_mem_eq_sum_image_val [Fintype (Set u)] {M : Type*} [AddCommMonoid M]
    (𝓐 : Set (Set ι)) {g : Set ι → M} (hg : ∀ J, g J ≠ 0 → J ⊆ u) :
    ∑ᶠ J ∈ 𝓐, g J = ∑ s : Set u, 𝓐.indicator g ((↑) '' s) := by
  rw [finsum_mem_def, ← finsum_mem_univ, finsum_mem_inter_support_eq' _ univ
    (range (image ((↑) : u → ι))) fun J hJ ↦ ?_, finsum_mem_range image_val_injective,
    finsum_eq_sum_of_fintype]
  simp [range_image, hg J (indicator_apply_ne_zero.1 hJ).2]

lemma monotone_indicator_image_val (h𝓐 : IsUpperSet 𝓐) :
    Monotone fun s : Set u ↦ 𝓐.indicator (1 : Set ι → ℝ) ((↑) '' s) := by
  intro s t hst
  by_cases hs : (↑) '' s ∈ 𝓐
  · simp [hs, h𝓐 (image_mono hst) hs]
  · simp [hs, indicator_nonneg]

variable [Countable ι]

lemma setBernoulli_real_eq_sum [Fintype (Set u)] (hu : u.Finite) (p : I)
    (𝓐 : Set (Set ι)) :
    setBer(u, p).real 𝓐 =
      ∑ s : Set u, setBer(u, p).real {(↑) '' s} * 𝓐.indicator 1 ((↑) '' s) := by
  rw [setBernoulli_real_eq_finsum hu,
    finsum_mem_eq_sum_image_val 𝓐 fun _ ↦ subset_of_setBernoulli_real_singleton_ne_zero]
  congr with s
  by_cases hs : (↑) '' s ∈ 𝓐 <;> simp [hs]

lemma setBernoulli_real_singleton_image_val (hu : u.Finite) (p : I) (s : Set u) :
    setBer(u, p).real {(↑) '' s} = p ^ s.ncard * (1 - p : ℝ) ^ sᶜ.ncard := by
  rw [setBernoulli_real_singleton p (Subtype.coe_image_subset u s) hu, ← image_val_compl,
    ncard_image_of_injective _ Subtype.val_injective,
    ncard_image_of_injective _ Subtype.val_injective]

lemma setBernoulli_real_singleton_image_val_mul (hu : u.Finite) (p : I) (a b : Set u) :
    setBer(u, p).real {(↑) '' a} * setBer(u, p).real {(↑) '' b} =
      setBer(u, p).real {(↑) '' (a ⊓ b)} * setBer(u, p).real {(↑) '' (a ⊔ b)} := by
  have := hu.to_subtype
  simp only [Set.inf_eq_inter, Set.sup_eq_union, setBernoulli_real_singleton_image_val hu, compl_inter,
    compl_union]
  rw [mul_mul_mul_comm, ← pow_add, ← pow_add, mul_mul_mul_comm (_ ^ (a ∩ b).ncard), ← pow_add,
    ← pow_add, ncard_inter_add_ncard_union, ncard_union_add_ncard_inter]

lemma setBernoulli_real_inter_le_mul (hu : u.Finite) (h𝓐 : IsUpperSet 𝓐) (h𝓑 : IsLowerSet 𝓑)
    (p : I) :
    setBer(u, p).real (𝓐 ∩ 𝓑) ≤ setBer(u, p).real 𝓐 * setBer(u, p).real 𝓑 := by
  classical
  have := hu.fintype
  have hfkg := fkg (fun s : Set u ↦ 𝓐.indicator 1 ((↑) '' s))
    (fun s : Set u ↦ 𝓑ᶜ.indicator 1 ((↑) '' s)) (fun s : Set u ↦ setBer(u, p).real {(↑) '' s})
    (fun _ ↦ measureReal_nonneg) (fun _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    (fun _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _) (monotone_indicator_image_val h𝓐)
    (monotone_indicator_image_val h𝓑.compl)
    fun a b ↦ (setBernoulli_real_singleton_image_val_mul hu p a b).le
  have h𝓐𝓑 := setBernoulli_real_eq_sum hu p (𝓐 ∩ 𝓑ᶜ)
  simp only [inter_indicator_one, Pi.mul_apply] at h𝓐𝓑
  rw [← setBernoulli_real_eq_sum hu, ← setBernoulli_real_eq_sum hu, ← h𝓐𝓑,
    (by simpa using (setBernoulli_real_eq_sum hu p univ).symm :
      ∑ s : Set u, setBer(u, p).real {(↑) '' s} = 1),
    setBernoulli_real_compl hu, ← sdiff_eq] at hfkg
  linarith [setBernoulli_real_inter_add_sdiff hu p 𝓐 𝓑]

lemma finsum_mem_ncard_mul_setBernoulli_real_eq_sum [Fintype u] (p : I)
    (𝓑 : Set (Set ι)) :
    ∑ᶠ J ∈ 𝓑, J.ncard * setBer(u, p).real {J} = ∑ v : u, setBer(u, p).real ({J | ↑v ∈ J} ∩ 𝓑) := by
  classical
  have h (v : u) : setBer(u, p).real ({J | ↑v ∈ J} ∩ 𝓑) =
      ∑ s : Set u, ({J | ↑v ∈ J} ∩ 𝓑).indicator (fun J ↦ setBer(u, p).real {J}) ((↑) '' s) := by
    rw [setBernoulli_real_eq_finsum u.toFinite,
      finsum_mem_eq_sum_image_val _ fun _ ↦ subset_of_setBernoulli_real_singleton_ne_zero]
  simp only [h]
  rw [Finset.sum_comm, finsum_mem_eq_sum_image_val _ fun _ hJ ↦
    subset_of_setBernoulli_real_singleton_ne_zero (right_ne_zero_of_mul hJ)]
  congr with s
  by_cases hs : (↑) '' s ∈ 𝓑 <;> simp [hs, indicator_apply, Finset.sum_ite,
    ncard_image_of_injective _ Subtype.val_injective, ncard_eq_toFinset_card']

lemma finsum_mem_ncard_mul_setBernoulli_real_le (hu : u.Finite) (h𝓑 : IsLowerSet 𝓑) (p : I) :
    ∑ᶠ J ∈ 𝓑, J.ncard * setBer(u, p).real {J} ≤ p * u.ncard * setBer(u, p).real 𝓑 := by
  have := hu.fintype
  rw [finsum_mem_ncard_mul_setBernoulli_real_eq_sum]
  grw [Finset.sum_le_sum fun v _ ↦ setBernoulli_real_inter_le_mul hu
    (isUpperSet_setOfPred.2 fun _ _ h hv ↦ h hv) h𝓑 p]
  simp [setBernoulli_real_setOf_mem]
  linarith

end ProbabilityTheory
end

-- HypergraphContainers.Hypergraph.RandomSet
section

open MeasureTheory ProbabilityTheory Set unitInterval

namespace Hypergraph

variable {α : Type*} {G H : Hypergraph α} {J L : Set α}

lemma setOf_singleton_mem_edgeSet_subset : {v | {v} ∈ E(H)} ⊆ V(H) :=
  fun _ hv ↦ singleton_subset_iff.1 (subset_vertexSet_of_mem_edgeSet hv)

lemma IsIndep.subset_sdiff_setOf_singleton_mem (hJ : H.IsIndep J) :
    J ⊆ V(H) \ {v | {v} ∈ E(H)} :=
  subset_sdiff.2 ⟨hJ.subset_vertexSet,
    disjoint_left.2 fun _ hv hvE ↦ hJ.not_subset hvE (singleton_subset_iff.2 hv)⟩

lemma Covers.setBernoulli_real_indepSets_le [Countable α] (h : G.Covers H) (p : I) :
    setBer(V(H), p).real G.indepSets ≤ setBer(V(H), p).real H.indepSets :=
  setBernoulli_real_mono fun _ hJ hG ↦ h.isIndep hG hJ

lemma setBernoulli_real_sep_indepSets_eq_pow_mul [Countable α] (hV : V(H).Finite) (hL : L ⊆ V(H)) (p : I) :
    setBer(V(H), p).real {J ∈ H.indepSets | L ⊆ J} =
      p ^ L.ncard * setBer(V(H) \ L, p).real (H.sdiff L).indepSets := by
  rw [setBernoulli_real_sep_subset_eq_pow_mul hV hL]
  congr 1
  exact setBernoulli_real_congr fun K hK ↦ by simp [isIndep_sdiff_iff hL, (subset_sdiff.1 hK).2]

lemma setBernoulli_real_indepSets_le_one_sub_pow [Countable α] (hV : V(H).Finite) (p : I) :
    setBer(V(H), p).real H.indepSets ≤ (1 - p) ^ {v | {v} ∈ E(H)}.ncard := by
  grw [setBernoulli_real_mono (𝓐 := H.indepSets) (𝓑 := {J | J ⊆ V(H) \ {v | ({v} : Set α) ∈ E(H)}})
    fun _ _ hJ ↦ IsIndep.subset_sdiff_setOf_singleton_mem hJ,
    setBernoulli_real_setOf_subset hV sdiff_subset,
    sdiff_sdiff_cancel_left setOf_singleton_mem_edgeSet_subset]

lemma finsum_mem_indepSets_ncard_mul_setBernoulli_real_le [Countable α] (hV : V(H).Finite) (p : I) :
    ∑ᶠ J ∈ H.indepSets, J.ncard * setBer(V(H), p).real {J} ≤
      p * V(H).ncard * setBer(V(H), p).real H.indepSets :=
  finsum_mem_ncard_mul_setBernoulli_real_le hV H.isLowerSet_indepSets p

lemma setBernoulli_real_indepSets_pos [Countable α] (hV : V(H).Finite) {p : I} (h : ∅ ∉ E(H)) (hp₁ : (p : ℝ) < 1) :
    0 < setBer(V(H), p).real H.indepSets := by
  have h₀ : ∅ ∈ H.indepSets := ⟨empty_subset _, fun e he he₀ ↦ h (subset_empty_iff.1 he₀ ▸ he)⟩
  grw [← measureReal_mono (singleton_subset_iff.2 h₀),
    setBernoulli_real_singleton p (empty_subset _) hV]
  simp only [ncard_empty, pow_zero, one_mul, sdiff_empty]
  exact pow_pos (sub_pos.2 hp₁) _

variable {p : I} {δ : ℝ}

lemma mul_le_finsum_setBernoulli_real_sep_mem (hV : V(H).Finite) (hH2 : ∀ e ∈ E(H), 2 ≤ e.ncard)
    (hhc : ∀ L, H.IsIndep L → (1 - δ) ^ L.ncard * p ^ L.ncard * setBer(V(H), p).real H.indepSets ≤
      setBer(V(H), p).real {J ∈ H.indepSets | L ⊆ J}) :
    (1 - δ) * p * V(H).ncard * setBer(V(H), p).real H.indepSets ≤
      ∑ᶠ v ∈ V(H), setBer(V(H), p).real {J ∈ H.indepSets | v ∈ J} := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hV, ncard_eq_toFinset_card _ hV]
  have h := Finset.card_nsmul_le_sum hV.toFinset
    (fun v ↦ setBer(V(H), p).real {J ∈ H.indepSets | v ∈ J})
    ((1 - δ) * p * setBer(V(H), p).real H.indepSets) ?_
  · rw [nsmul_eq_mul] at h
    linarith
  intro v hv
  have hv' : H.IsIndep {v} := ⟨singleton_subset_iff.2 (hV.mem_toFinset.1 hv), fun e he hev ↦ by
    rcases subset_singleton_iff_eq.1 hev with rfl | rfl <;> simpa using hH2 _ he⟩
  simpa using hhc {v} hv'

lemma mul_log_one_sub_le_log_setBernoulli_real_indepSets [Countable α] (hV : V(H).Finite) (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    (hH2 : ∀ e ∈ E(H), 2 ≤ e.ncard)
    (hhc : ∀ L, H.IsIndep L → (1 - δ) ^ L.ncard * p ^ L.ncard * setBer(V(H), p).real H.indepSets ≤
      setBer(V(H), p).real {J ∈ H.indepSets | L ⊆ J}) :
    δ * V(H).ncard * Real.log (1 - p) ≤ Real.log (setBer(V(H), p).real H.indepSets) := by
  have hZ := setBernoulli_real_indepSets_pos hV (fun h ↦ by simpa using hH2 ∅ h) hp₁
  refine le_of_mul_le_mul_left ?_ (mul_pos hp₀ hZ)
  nlinarith [mul_le_finsum_setBernoulli_real_sep_mem hV hH2 hhc,
    mul_log_one_sub_le_mul_log_setBernoulli_real hV H.isLowerSet_indepSets p,
    Real.log_neg (sub_pos.2 hp₁) (by linarith : 1 - (p : ℝ) < 1)]

end Hypergraph
end

-- HypergraphContainers.Interpolating.Algorithm
section

open MeasureTheory ProbabilityTheory Set

namespace Hypergraph

variable {α : Type*}

def insertEdge (G : Hypergraph α) (L : Set α) : Hypergraph α where
  vertexSet := V(G) ∪ L
  edgeSet := insert L E(G)
  subset_vertexSet_of_mem_edgeSet' := by
    rintro e (rfl | he)
    · exact subset_union_right
    · exact (subset_vertexSet_of_mem_edgeSet he).trans subset_union_left

@[simp] lemma insertEdge_vertexSet (G : Hypergraph α) (L : Set α) :
    V(insertEdge G L) = V(G) ∪ L := rfl

@[simp] lemma insertEdge_edgeSet (G : Hypergraph α) (L : Set α) :
    E(insertEdge G L) = insert L E(G) := rfl

lemma sdiff_covers (G : Hypergraph α) (L : Set α) : (G.sdiff L).Covers G :=
  fun e he ↦ ⟨e \ L, ⟨e, he, rfl⟩, sdiff_subset⟩

lemma insertEdge_covers (G : Hypergraph α) (L : Set α) : (G.insertEdge L).Covers G :=
  fun e he ↦ ⟨e, .inr he, subset_rfl⟩

lemma IsIndep.subset_diff_setOf_singleton_mem {G : Hypergraph α} {J : Set α} (hJ : G.IsIndep J) :
    J ⊆ V(G) \ {v | {v} ∈ E(G)} :=
  fun _ hv ↦ ⟨hJ.subset_vertexSet hv, fun hvE ↦ hJ.not_subset hvE (singleton_subset_iff.2 hv)⟩

lemma indepSets_induce_of_subset {G : Hypergraph α} {W : Set α} (hW : W ⊆ V(G))
    (h : ∀ J ∈ G.indepSets, J ⊆ W) : (G.induce W).indepSets = G.indepSets := by
  ext K
  refine ⟨fun ⟨hKW, hK⟩ ↦ ⟨hKW.trans hW, fun e he heK ↦ hK e ⟨he, heK.trans hKW⟩ heK⟩,
    fun hK ↦ ⟨h K hK, fun e he ↦ hK.not_subset he.1⟩⟩

lemma one_sub_pow_le_setBernoulli_real_indepSets [Countable α] {G : Hypergraph α}
    (hV : V(G).Finite) (h : ∅ ∉ E(G)) (p : unitInterval) :
    (1 - p : ℝ) ^ V(G).ncard ≤ setBer(V(G), p).real G.indepSets := by
  have h₀ : G.IsIndep ∅ := ⟨empty_subset _, fun e he he₀ ↦ h (subset_empty_iff.1 he₀ ▸ he)⟩
  calc (1 - p : ℝ) ^ V(G).ncard = setBer(V(G), p).real {∅} := by
        simp [setBernoulli_real_singleton p (empty_subset _) hV]
    _ ≤ _ := measureReal_mono (singleton_subset_iff.2 h₀)

end Hypergraph

namespace HypergraphContainers.Interpolating

open Hypergraph

variable {α : Type*} (p : unitInterval) (δ : ℝ) {G H : Hypergraph α} {I L S : Set α}

def Selectable (G : Hypergraph α) (L : Set α) : Prop :=
  G.IsIndep L ∧ setBer(V(G), p).real {J ∈ G.indepSets | L ⊆ J} <
    (1 - δ) ^ L.ncard * p ^ L.ncard * setBer(V(G), p).real G.indepSets

def Stopped (G : Hypergraph α) : Prop :=
  ∀ L, ¬Selectable p δ G L

noncomputable def pivot (G : Hypergraph α) : Set α :=
  Classical.epsilon (Selectable p δ G)

open scoped Classical in

noncomputable def step (I : Set α) (st : Hypergraph α × Set α) : Hypergraph α × Set α :=
  if Stopped p δ st.1 then st
  else if pivot p δ st.1 ⊆ I then (st.1.sdiff (pivot p δ st.1), st.2 ∪ pivot p δ st.1)
  else (st.1.insertEdge (pivot p δ st.1), st.2)

noncomputable def run (I : Set α) (H : Hypergraph α) (i : ℕ) : Hypergraph α × Set α :=
  (step p δ I)^[i] (H, ∅)

def container (G : Hypergraph α) (S : Set α) : Set α :=
  S ∪ (V(G) \ {v | {v} ∈ E(G)})

structure RunInv (H : Hypergraph α) (I : Set α) (st : Hypergraph α × Set α) : Prop where
  
  vertexSet_eq : V(st.1) = V(H) \ st.2
  
  empty_notMem : ∅ ∉ E(st.1)
  
  covers : st.1.Covers H
  
  subset : st.2 ⊆ I
  
  isIndep : st.1.IsIndep (I \ st.2)
  
  setBernoulli_real_le : setBer(V(st.1), p).real st.1.indepSets ≤ (1 - δ) ^ st.2.ncard

variable {p δ}

lemma selectable_pivot (h : ¬Stopped p δ G) : Selectable p δ G (pivot p δ G) := by
  obtain ⟨L, hL⟩ := not_forall_not.1 h
  exact Classical.epsilon_spec ⟨L, hL⟩

lemma Selectable.nonempty (h : Selectable p δ G L) : L.Nonempty := by
  rw [nonempty_iff_ne_empty]
  rintro rfl
  have h' := h.2
  simp only [empty_subset, and_true, ofPred_mem_eq, ncard_empty, pow_zero, one_mul] at h'
  exact h'.false

@[simp]
lemma run_zero (I : Set α) (H : Hypergraph α) : run p δ I H 0 = (H, ∅) := rfl

lemma run_succ (I : Set α) (H : Hypergraph α) (i : ℕ) :
    run p δ I H (i + 1) = step p δ I (run p δ I H i) :=
  Function.iterate_succ_apply' _ _ _

lemma step_of_stopped {st : Hypergraph α × Set α} (I : Set α) (h : Stopped p δ st.1) :
    step p δ I st = st :=
  if_pos h

namespace RunInv

variable {st : Hypergraph α × Set α}

lemma step [Countable α] (hV : V(H).Finite) (hIV : I ⊆ V(H)) (hp₀ : 0 < p) (hδ : δ < 1)
    (h : RunInv p δ H I st) : RunInv p δ H I (step p δ I st) := by
  obtain ⟨G, S⟩ := st
  by_cases hstop : Stopped p δ G
  · rwa [step_of_stopped I hstop]
  obtain ⟨hL, hLprob⟩ := selectable_pivot hstop
  have hLne := (selectable_pivot hstop).nonempty
  set L := pivot p δ G
  have hLV : L ⊆ V(G) := hL.subset_vertexSet
  have hLS : Disjoint L S := (subset_sdiff.1 (h.vertexSet_eq ▸ hLV)).2
  have hGV : V(G).Finite := h.vertexSet_eq ▸ hV.sdiff
  rw [Interpolating.step, if_neg hstop]
  split_ifs with hLI
  · refine ⟨?_, ?_, (G.sdiff_covers L).trans h.covers, union_subset h.subset hLI, ?_, ?_⟩
    · rw [sdiff_vertexSet, h.vertexSet_eq, sdiff_sdiff]
    · rintro ⟨e, he, heL⟩
      exact hL.not_subset he (sdiff_eq_empty.1 heL)
    · refine (isIndep_sdiff_iff hLV).2 ⟨disjoint_sdiff_left.mono_right subset_union_right, ?_⟩
      rw [(by grind : I \ (S ∪ L) ∪ L = I \ S)]
      exact h.isIndep
    · have hS : S.Finite := hV.subset (h.subset.trans hIV)
      have hp : (0 : ℝ) < p := hp₀
      rw [ncard_union_eq hLS.symm hS (hGV.subset hLV), pow_add]
      refine le_of_mul_le_mul_left ?_ (pow_pos hp L.ncard)
      rw [sdiff_vertexSet, ← setBernoulli_real_sep_indepSets_eq_pow_mul hGV hLV]
      calc _ ≤ (1 - δ) ^ L.ncard * p ^ L.ncard * setBer(V(G), p).real G.indepSets := hLprob.le
        _ ≤ (1 - δ) ^ L.ncard * p ^ L.ncard * (1 - δ) ^ S.ncard :=
          mul_le_mul_of_nonneg_left h.setBernoulli_real_le
            (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg hp.le _))
        _ = _ := by ring
  · refine ⟨?_, ?_, (G.insertEdge_covers L).trans h.covers, h.subset, ?_, ?_⟩
    · rw [insertEdge_vertexSet, union_eq_left.2 hLV, h.vertexSet_eq]
    · rintro (h₀ | h₀)
      exacts [hLne.ne_empty h₀.symm, h.empty_notMem h₀]
    · refine ⟨h.isIndep.subset_vertexSet.trans subset_union_left, ?_⟩
      rintro e (rfl | he) heI
      exacts [hLI (heI.trans sdiff_subset), h.isIndep.not_subset he heI]
    · rw [insertEdge_vertexSet, union_eq_left.2 hLV]
      exact ((G.insertEdge_covers L).setBernoulli_real_indepSets_le p).trans
        h.setBernoulli_real_le

end RunInv

lemma runInv_init (hI : H.IsIndep I) : RunInv p δ H I (H, ∅) where
  vertexSet_eq := sdiff_empty.symm
  empty_notMem h₀ := hI.not_subset h₀ (empty_subset I)
  covers := .refl H
  subset := empty_subset I
  isIndep := by rwa [sdiff_empty]
  setBernoulli_real_le := by simp

lemma runInv_run [Countable α] (hV : V(H).Finite) (hI : H.IsIndep I) (hp₀ : 0 < p) (hδ : δ < 1)
    (i : ℕ) : RunInv p δ H I (run p δ I H i) := by
  induction i with
  | zero => exact runInv_init hI
  | succ i ih =>
    rw [run_succ]
    exact ih.step hV hI.subset_vertexSet hp₀ hδ

variable {st : Hypergraph α × Set α}

lemma vertexSet_step_subset (I : Set α) : V((step p δ I st).1) ⊆ V(st.1) := by
  rw [step]
  split_ifs with hstop hLI
  · exact subset_rfl
  · exact sdiff_subset
  · exact union_subset subset_rfl (selectable_pivot hstop).1.subset_vertexSet

lemma vertexSet_run_subset (I : Set α) (H : Hypergraph α) (i : ℕ) :
    V((run p δ I H i).1) ⊆ V(H) := by
  induction i with
  | zero => exact subset_rfl
  | succ i ih =>
    rw [run_succ]
    exact (vertexSet_step_subset I).trans ih

lemma indepSets_step_ssubset (I : Set α) (hstop : ¬Stopped p δ st.1) :
    (step p δ I st).1.indepSets ⊂ st.1.indepSets := by
  obtain ⟨hL, -⟩ := selectable_pivot hstop
  have hLne := (selectable_pivot hstop).nonempty
  rw [step, if_neg hstop]
  split_ifs with hLI
  · refine ssubset_iff_of_subset (fun J hJ ↦ ?_) |>.2 ⟨_, hL, fun hL' ↦ ?_⟩
    · exact ((isIndep_sdiff_iff hL.subset_vertexSet).1 hJ).2.mono subset_union_left
    · obtain ⟨v, hv⟩ := hLne
      exact (hL'.1 hv).2 hv
  · refine ssubset_iff_of_subset (fun J hJ ↦ ?_) |>.2 ⟨_, hL, fun hL' ↦ ?_⟩
    · exact (insertEdge_covers _ _).isIndep hJ
        (hJ.1.trans (union_subset subset_rfl hL.subset_vertexSet))
    · exact hL'.not_subset (mem_insert _ _) subset_rfl

lemma run_eq_of_stopped {i j : ℕ} (h : Stopped p δ (run p δ I H i).1) (hij : i ≤ j) :
    run p δ I H j = run p δ I H i := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hij ih => rw [run_succ, ih, step_of_stopped I h]

lemma run_snd_mono (I : Set α) (H : Hypergraph α) {i j : ℕ} (hij : i ≤ j) :
    (run p δ I H i).2 ⊆ (run p δ I H j).2 := by
  induction j, hij using Nat.le_induction with
  | base => exact subset_rfl
  | succ j hij ih =>
    refine ih.trans ?_
    rw [run_succ, step]
    split_ifs
    exacts [subset_rfl, subset_union_left, subset_rfl]

lemma stopped_run (hV : V(H).Finite) (I : Set α) :
    Stopped p δ (run p δ I H (𝒫 V(H)).ncard).1 := by
  by_contra hcon
  have hnot (j : ℕ) (hj : j ≤ (𝒫 V(H)).ncard) : ¬Stopped p δ (run p δ I H j).1 := by
    intro hstop
    rw [run_eq_of_stopped hstop hj] at hcon
    exact hcon hstop
  have hfin (j : ℕ) : (run p δ I H j).1.indepSets.Finite :=
    hV.finite_subsets.subset fun J hJ ↦ hJ.1.trans (vertexSet_run_subset I H j)
  have hshrink (i : ℕ) (hi : i ≤ (𝒫 V(H)).ncard) :
      (run p δ I H i).1.indepSets.ncard + i ≤ H.indepSets.ncard := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hlt := ncard_lt_ncard (indepSets_step_ssubset I (hnot i (by omega))) (hfin i)
      rw [← run_succ] at hlt
      grind
  have hpos := (ncard_pos (hfin (𝒫 V(H)).ncard)).2 ⟨_, (selectable_pivot hcon).1⟩
  have : H.indepSets.ncard ≤ (𝒫 V(H)).ncard := ncard_le_ncard (fun J hJ ↦ hJ.1) hV.finite_subsets
  grind

lemma run_congr [Countable α] (hV : V(H).Finite) (hp₀ : 0 < p) (hδ : δ < 1) {I' : Set α}
    (hI : H.IsIndep I) (hI' : H.IsIndep I')
    (hS : (run p δ I H (𝒫 V(H)).ncard).2 = (run p δ I' H (𝒫 V(H)).ncard).2) (i : ℕ) :
    run p δ I H i = run p δ I' H i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [run_succ, run_succ, ih]
    by_cases hstop : Stopped p δ (run p δ I' H i).1
    · rw [step_of_stopped I hstop, step_of_stopped I' hstop]
    have hi : i + 1 ≤ (𝒫 V(H)).ncard := by
      by_contra hge
      rw [run_eq_of_stopped (stopped_run hV I') (by omega)] at hstop
      exact hstop (stopped_run hV I')
    have hpiv {I₁ I₂ : Set α} (hI₂ : H.IsIndep I₂) (hrun : run p δ I₁ H i = run p δ I' H i)
        (hS' : (run p δ I₁ H (𝒫 V(H)).ncard).2 = (run p δ I₂ H (𝒫 V(H)).ncard).2)
        (h : pivot p δ (run p δ I' H i).1 ⊆ I₁) : pivot p δ (run p δ I' H i).1 ⊆ I₂ := by
      have hmem : pivot p δ (run p δ I' H i).1 ⊆ (run p δ I₁ H (i + 1)).2 := by
        rw [run_succ, hrun, step, if_neg hstop, if_pos h]
        exact subset_union_right
      exact (hmem.trans (run_snd_mono I₁ H hi)).trans
        (hS' ▸ (runInv_run hV hI₂ hp₀ hδ _).subset)
    rw [step, step, if_neg hstop, if_neg hstop]
    by_cases hLI : pivot p δ (run p δ I' H i).1 ⊆ I'
    · rw [if_pos (hpiv hI rfl hS.symm hLI), if_pos hLI]
    · rw [if_neg (mt (hpiv hI' ih hS) hLI), if_neg hLI]

namespace RunInv

variable {G : Hypergraph α}

lemma disjoint_vertexSet (h : RunInv p δ H I (G, S)) : Disjoint V(G) S :=
  h.vertexSet_eq ▸ disjoint_sdiff_left

lemma container_sdiff (h : RunInv p δ H I (G, S)) :
    container G S \ S = V(G) \ {v | {v} ∈ E(G)} := by
  rw [container, union_sdiff_left, sdiff_eq_left.2 (h.disjoint_vertexSet.mono_left sdiff_subset)]

lemma subset_container (h : RunInv p δ H I (G, S)) : I ⊆ container G S := by
  intro v hv
  by_cases hvS : v ∈ S
  · exact .inl hvS
  · exact .inr (h.isIndep.subset_diff_setOf_singleton_mem ⟨hv, hvS⟩)

lemma container_subset (hIV : I ⊆ V(H)) (h : RunInv p δ H I (G, S)) : container G S ⊆ V(H) :=
  union_subset (h.subset.trans hIV) (sdiff_subset.trans (h.vertexSet_eq ▸ sdiff_subset))

lemma covers_induce (h : RunInv p δ H I (G, S)) :
    (G.induce (container G S \ S)).Covers (H.induce (container G S)) := by
  rintro f ⟨hf, hfC⟩
  obtain ⟨e, he, hef⟩ := h.covers f hf
  refine ⟨e, ⟨he, ?_⟩, hef⟩
  rw [subset_sdiff]
  exact ⟨hef.trans hfC, h.disjoint_vertexSet.mono_left (subset_vertexSet_of_mem_edgeSet he)⟩

lemma two_le_ncard (hV : V(H).Finite) (h : RunInv p δ H I (G, S)) {e : Set α}
    (he : e ∈ E(G.induce (container G S \ S))) : 2 ≤ e.ncard := by
  obtain ⟨he, heC⟩ := he
  rw [h.container_sdiff] at heC
  have hef : e.Finite :=
    hV.subset ((subset_vertexSet_of_mem_edgeSet he).trans (h.vertexSet_eq ▸ sdiff_subset))
  by_contra hcard
  obtain h₀ | h₁ : e.ncard = 0 ∨ e.ncard = 1 := by omega
  · exact h.empty_notMem ((ncard_eq_zero hef).1 h₀ ▸ he)
  · obtain ⟨v, rfl⟩ := ncard_eq_one.1 h₁
    exact (heC (mem_singleton v)).2 he

lemma setBernoulli_real_le_of_stopped [Countable α] (hV : V(H).Finite) (hp₁ : (p : ℝ) < 1)
    (h : RunInv p δ H I (G, S)) (hstop : Stopped p δ G) {L : Set α}
    (hL : (G.induce (container G S \ S)).IsIndep L) :
    (1 - δ) ^ L.ncard * p ^ L.ncard *
        setBer(container G S \ S, p).real (G.induce (container G S \ S)).indepSets ≤
      setBer(container G S \ S, p).real
        {J ∈ (G.induce (container G S \ S)).indepSets | L ⊆ J} := by
  have hGV : V(G).Finite := hV.subset (h.vertexSet_eq ▸ sdiff_subset)
  rw [h.container_sdiff] at hL ⊢
  have hW : V(G) \ {v | {v} ∈ E(G)} ⊆ V(G) := sdiff_subset
  have hind := indepSets_induce_of_subset hW fun J hJ ↦ IsIndep.subset_diff_setOf_singleton_mem hJ
  rw [← mem_indepSets, hind] at hL
  rw [hind]
  have hstop' := not_lt.1 fun hlt ↦ hstop L ⟨hL, hlt⟩
  rw [setBernoulli_real_eq_pow_mul hGV hW (𝓐 := G.indepSets)
      (fun J hJ ↦ hJ.subset_diff_setOf_singleton_mem),
    setBernoulli_real_eq_pow_mul hGV hW (𝓐 := {J ∈ G.indepSets | L ⊆ J})
      (fun J hJ ↦ hJ.1.subset_diff_setOf_singleton_mem)] at hstop'
  have hc : (0 : ℝ) < (1 - p) ^ (V(G) \ (V(G) \ {v | {v} ∈ E(G)})).ncard :=
    pow_pos (by linarith) _
  nlinarith

lemma sdiff_container (h : RunInv p δ H I (G, S)) :
    V(H) \ container G S = V(G) \ (container G S \ S) := by
  rw [h.container_sdiff, container, ← sdiff_sdiff, ← h.vertexSet_eq]

lemma mul_log_one_sub_le_log_setBernoulli_real [Countable α] (hV : V(H).Finite)
    (hp₀ : 0 < p) (hp₁ : (p : ℝ) < 1) (h : RunInv p δ H I (G, S)) (hstop : Stopped p δ G) :
    ((V(H) \ container G S).ncard + δ * (container G S \ S).ncard) * Real.log (1 - p) ≤
      Real.log (setBer(V(G), p).real G.indepSets) := by
  have hGV : V(G).Finite := hV.subset (h.vertexSet_eq ▸ sdiff_subset)
  have hW : container G S \ S ⊆ V(G) := h.container_sdiff ▸ sdiff_subset
  have hind := indepSets_induce_of_subset hW fun J hJ ↦
    h.container_sdiff ▸ hJ.subset_diff_setOf_singleton_mem
  have hlow := mul_log_one_sub_le_log_setBernoulli_real_indepSets
    (H := G.induce (container G S \ S)) (hGV.subset hW) hp₀ hp₁
    (fun e he ↦ h.two_le_ncard hV he) fun L hL ↦ h.setBernoulli_real_le_of_stopped hV hp₁ hstop hL
  have hpos := (pow_pos (sub_pos.2 hp₁) _).trans_le (one_sub_pow_le_setBernoulli_real_indepSets
    (G := G.induce (container G S \ S)) (hGV.subset hW)
    (fun h₀ ↦ by simpa using h.two_le_ncard hV h₀) p)
  rw [hind, induce_vertexSet] at hlow hpos
  rw [setBernoulli_real_eq_pow_mul (𝓐 := G.indepSets) hGV hW (fun J hJ ↦ h.container_sdiff ▸
      IsIndep.subset_diff_setOf_singleton_mem hJ) p, Real.log_mul (by positivity) hpos.ne',
    Real.log_pow, h.sdiff_container, add_mul]
  linarith

lemma mul_ncard_le [Countable α] (hV : V(H).Finite) (hIV : I ⊆ V(H)) (hp₀ : 0 < p)
    (hpδ : p ≤ δ) (hδ : δ < 1) (h : RunInv p δ H I (G, S)) (hstop : Stopped p δ G) :
    δ * S.ncard ≤ p * ((V(H) \ container G S).ncard + δ * (container G S).ncard) := by
  have hp₁ : (p : ℝ) < 1 := hpδ.trans_lt hδ
  have hδ₀ : 0 < δ := (unitInterval.coe_pos.2 hp₀).trans_le hpδ
  have hGV : V(G).Finite := hV.subset (h.vertexSet_eq ▸ sdiff_subset)
  have hZ := (pow_pos (sub_pos.2 hp₁) _).trans_le
    (one_sub_pow_le_setBernoulli_real_indepSets hGV h.empty_notMem p)
  have hup := Real.log_le_log hZ h.setBernoulli_real_le
  rw [Real.log_pow] at hup
  grw [← ncard_le_ncard (sdiff_subset : container G S \ S ⊆ container G S)
    (hV.subset (h.container_subset hIV))]
  · exact mul_le_mul_of_mul_log_one_sub_le_mul_log_one_sub hp₀ hpδ hδ (by positivity)
      ((h.mul_log_one_sub_le_log_setBernoulli_real hV hp₀ hp₁ hstop).trans hup)
  · exact unitInterval.nonneg p

end RunInv

theorem exists_fingerprints_containers [Countable α] (hV : V(H).Finite) (hp₀ : 0 < p)
    (hpδ : p ≤ δ) (hδ : δ < 1) :
    ∃ (𝒮 : Set (Set α)) (g f : Set α → Set α),
      (∀ I, H.IsIndep I → g I ∈ 𝒮 ∧ g I ⊆ I ∧ I ⊆ f (g I)) ∧
      ∀ S ∈ 𝒮, S ⊆ V(H) ∧ f S ⊆ V(H) ∧
        δ * S.ncard ≤ p * ((V(H) \ f S).ncard + δ * (f S).ncard) ∧
        ∃ G : Hypergraph α, V(G) = f S \ S ∧ (∀ e ∈ E(G), 2 ≤ e.ncard) ∧
          G.Covers (H.induce (f S)) ∧ ∀ L, G.IsIndep L →
            (1 - δ) ^ L.ncard * p ^ L.ncard * setBer(V(G), p).real G.indepSets ≤
              setBer(V(G), p).real {J ∈ G.indepSets | L ⊆ J} := by
  classical
  set N := (𝒫 V(H)).ncard
  set g : Set α → Set α := fun I ↦ (run p δ I H N).2
  set f : Set α → Set α := fun S ↦
    if h : ∃ I, H.IsIndep I ∧ g I = S then container (run p δ h.choose H N).1 S else ∅
  have hrun {I : Set α} (hI : H.IsIndep I) := runInv_run hV hI hp₀ hδ N
  have hf {I : Set α} (hI : H.IsIndep I) : f (g I) = container (run p δ I H N).1 (g I) := by
    have hex : ∃ I', H.IsIndep I' ∧ g I' = g I := ⟨I, hI, rfl⟩
    simp only [f, dif_pos hex]
    rw [run_congr hV hp₀ hδ hex.choose_spec.1 hI hex.choose_spec.2 N]
  refine ⟨g '' H.indepSets, g, f, fun I hI ↦ ⟨mem_image_of_mem g hI, (hrun hI).subset, ?_⟩, ?_⟩
  · rw [hf hI]
    exact (hrun hI).subset_container
  · rintro _ ⟨I, hI, rfl⟩
    rw [hf hI]
    have h := hrun hI
    have hIV : I ⊆ V(H) := IsIndep.subset_vertexSet hI
    refine ⟨h.subset.trans hIV, h.container_subset hIV,
      h.mul_ncard_le hV hIV hp₀ hpδ hδ (stopped_run hV I), _, rfl,
      fun e he ↦ h.two_le_ncard hV he, h.covers_induce,
      fun L hL ↦ h.setBernoulli_real_le_of_stopped hV (hpδ.trans_lt hδ) (stopped_run hV I) hL⟩

end HypergraphContainers.Interpolating
end

/- Build a cover with small weight by iteratively shortening the edges
   that still need to be covered. The weight of an edge of size r is q^r. -/

-- HypergraphContainers.Sprinkle.Rounds
section

namespace HypergraphContainers.Sprinkle

def nextk (L k : ℕ) : ℕ := k - 1 - (k - 1) / L

lemma nextk_lt {L k : ℕ} (hk : 1 ≤ k) : nextk L k < k := by
  grind [nextk]

lemma sub_nextk {L k : ℕ} (hk : 1 ≤ k) : k - nextk L k = 1 + (k - 1) / L := by
  have := Nat.div_le_self (k - 1) L
  grind [nextk]

lemma nextk_sub_one_le {L : ℕ} (hL : 1 ≤ L) (k : ℕ) :
    ((nextk L k - 1 : ℕ) : ℝ) ≤ (k - 1 : ℕ) * (1 - 1 / L) := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hdiv : ((k - 1 : ℕ) : ℝ) < ((k - 1) / L + 1 : ℕ) * L := by
    exact_mod_cast (Nat.lt_div_mul_add (a := k - 1) (by omega : 0 < L)).trans_eq (by ring)
  rw [mul_one_sub, mul_one_div, nextk]
  generalize (k - 1) / L = d at hdiv ⊢
  rcases le_or_gt (d + 1) (k - 1) with h | h
  · rw [Nat.cast_sub (by omega : 1 ≤ k - 1 - d), Nat.cast_sub (by omega : d ≤ k - 1)]
    push_cast at hdiv ⊢
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < L)).2 hdiv
    linarith
  · rw [(by omega : k - 1 - d - 1 = 0), Nat.cast_zero, sub_nonneg]
    exact div_le_self (by positivity) hL'

lemma iterate_nextk_sub_one_le {L : ℕ} (hL : 1 ≤ L) (r i : ℕ) :
    (((nextk L)^[i] r - 1 : ℕ) : ℝ) ≤ (r - 1 : ℕ) * (1 - 1 / L) ^ i := by
  have : (0 : ℝ) ≤ 1 - 1 / L := sub_nonneg.2 (div_le_self zero_le_one (by exact_mod_cast hL))
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', pow_succ, ← mul_assoc]
    grw [nextk_sub_one_le hL, ih]

lemma one_sub_one_div_pow_le {L : ℕ} (hL : 1 ≤ L) (r : ℕ) :
    (1 - 1 / L : ℝ) ^ ⌈(L : ℝ) * Real.log (r + 1)⌉₊ ≤ 1 / (r + 1) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have : (0 : ℝ) ≤ 1 - 1 / L := sub_nonneg.2 (div_le_self zero_le_one (by exact_mod_cast hL))
  have hs : Real.log (r + 1) ≤ ⌈(L : ℝ) * Real.log (r + 1)⌉₊ / L := by
    rw [le_div_iff₀' hL']
    exact Nat.le_ceil _
  calc (1 - 1 / L : ℝ) ^ ⌈(L : ℝ) * Real.log (r + 1)⌉₊
      ≤ Real.exp (-(1 / L)) ^ ⌈(L : ℝ) * Real.log (r + 1)⌉₊ := by
        gcongr
        linarith [Real.add_one_le_exp (-(1 / L : ℝ))]
    _ = Real.exp (-(⌈(L : ℝ) * Real.log (r + 1)⌉₊ / L)) := by
        rw [← Real.exp_nat_mul]
        ring_nf
    _ ≤ Real.exp (-Real.log (r + 1)) := by gcongr
    _ = 1 / (r + 1) := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div]

theorem iterate_nextk_eq_zero {L : ℕ} (hL : 1 ≤ L) (r : ℕ) :
    (nextk L)^[⌈(L : ℝ) * Real.log (r + 1)⌉₊ + 1] r = 0 := by
  have hlt : (((nextk L)^[⌈(L : ℝ) * Real.log (r + 1)⌉₊] r - 1 : ℕ) : ℝ) < 1 := by
    grw [iterate_nextk_sub_one_le hL, one_sub_one_div_pow_le hL,
      (by exact_mod_cast Nat.sub_le r 1 : ((r - 1 : ℕ) : ℝ) ≤ r), mul_one_div,
      div_lt_one (by positivity)]
    linarith
  rw [Function.iterate_succ_apply', nextk]
  simp [Nat.cast_lt_one.1 hlt]

end HypergraphContainers.Sprinkle
end

-- HypergraphContainers.Hypergraph.Fragment
section

open Set

namespace Hypergraph

variable {α : Type*} {H : Hypergraph α} {e F T W : Set α}

def minimalFragments (H : Hypergraph α) (W : Set α) : Hypergraph α :=
  (H.sdiff W).minimal

lemma exists_mem_sdiff_eq_of_mem_minimalFragments (hT : T ∈ E(H.minimalFragments W)) :
    ∃ e ∈ E(H), e \ W = T :=
  hT.prop

lemma disjoint_of_mem_minimalFragments (hT : T ∈ E(H.minimalFragments W)) : Disjoint T W := by
  obtain ⟨e, -, rfl⟩ := hT.prop
  exact disjoint_sdiff_left

lemma subset_of_mem_minimalFragments (hT : T ∈ E(H.minimalFragments W)) (he : e ∈ E(H))
    (heWT : e ⊆ W ∪ T) : T ⊆ e :=
  (hT.le_of_le ⟨e, he, rfl⟩ (sdiff_subset_iff.2 heWT)).trans sdiff_subset

lemma exists_mem_minimalFragments_subset (hE : E(H).Finite) (he : e ∈ E(H)) (W : Set α) :
    ∃ T ∈ E(H.minimalFragments W), T ⊆ e := by
  obtain ⟨T, hT, hTe⟩ :=
    exists_mem_minimal_subset (H := H.sdiff W) (hE.image (· \ W)) ⟨e, he, rfl⟩
  exact ⟨T, hT, hTe.trans sdiff_subset⟩

lemma sep_eq_of_subset_sdiff_mem_minimalFragments (he : e ∈ E(H))
    (hT : e \ W ∈ E(H.minimalFragments W)) (hF : F ⊆ e \ W) :
    {x ∈ W ∪ F | x ∉ e \ F ∧ ∀ f ∈ E(H), f ⊆ W ∪ F ∪ e \ F → x ∈ f} = F := by
  have hFe : F ⊆ e := hF.trans sdiff_subset
  ext x
  constructor
  · rintro ⟨-, hxe, hx⟩
    by_contra hxF
    exact hxe ⟨hx e he (by grind), hxF⟩
  · intro hx
    refine ⟨.inr hx, fun h ↦ h.2 hx, ?_⟩
    intro f hf hfe
    exact subset_of_mem_minimalFragments hT hf (by grind) (hF hx)

end Hypergraph
end

-- HypergraphContainers.Sprinkle.Switch
section

open MeasureTheory ProbabilityTheory Set

namespace HypergraphContainers.Sprinkle

open Hypergraph

variable {α : Type*}

def refinedFragments (K K' : Hypergraph α) (X : Set α) : Hypergraph α :=
  (K.minimalFragments X).restrict {T | ∃ T' ∈ E(K'.minimalFragments X), T ⊆ T'}

lemma card_filter_card_le_le (u : Finset α) (j : ℕ) :
    {T ∈ u.powerset | T.card ≤ j}.card ≤ (u.card + 1) ^ j := by
  classical
  have h : {T ∈ u.powerset | T.card ≤ j} = (Finset.range (j + 1)).biUnion u.powersetCard := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard]
    exact ⟨fun ⟨hTu, hTj⟩ ↦ ⟨_, by grind, hTu, rfl⟩, fun ⟨_, ha, hTu, hTa⟩ ↦ ⟨hTu, by grind⟩⟩
  grw [h, Finset.card_biUnion_le, add_pow]
  simp only [Finset.card_powersetCard, one_pow, mul_one]
  gcongr with l hl
  exact (Nat.choose_le_pow _ _).trans (Nat.le_mul_of_pos_right _ (Nat.choose_pos (by grind)))

lemma ncard_setOf_subset_ncard_le_le {s : Set α} (hs : s.Finite) (j : ℕ) :
    {T | T ⊆ s ∧ T.ncard ≤ j}.ncard ≤ (s.ncard + 1) ^ j := by
  classical
  have h : {T | T ⊆ s ∧ T.ncard ≤ j} =
      (↑) '' (↑({T ∈ hs.toFinset.powerset | T.card ≤ j} : Finset (Finset α)) : Set (Finset α)) := by
    ext T
    constructor
    · rintro ⟨hTs, hTj⟩
      refine ⟨(hs.subset hTs).toFinset, ?_, (hs.subset hTs).coe_toFinset⟩
      simpa [← ncard_eq_toFinset_card T (hs.subset hTs)] using ⟨hTs, hTj⟩
    · rintro ⟨T, hT, rfl⟩
      simp_all
  rw [h, ncard_image_of_injective _ Finset.coe_injective, ncard_coe_finset,
    ncard_eq_toFinset_card s hs]
  exact card_filter_card_le_le _ j

section Pairs

variable {β γ : Type*} {s : Set β} {A : β → Set γ} {P : Set (β × γ)}

lemma finite_of_forall_mem_iff (hs : s.Finite) (hA : ∀ x, (A x).Finite)
    (hP : ∀ z, z ∈ P ↔ z.1 ∈ s ∧ z.2 ∈ A z.1) : P.Finite := by
  refine (hs.prod (hs.biUnion fun x _ ↦ hA x)).subset ?_
  rintro ⟨x, a⟩ hxa
  obtain ⟨hx, ha⟩ := (hP _).1 hxa
  exact ⟨hx, mem_biUnion hx ha⟩

lemma finsum_mem_mul_ncard (hs : s.Finite) (hA : ∀ x, (A x).Finite)
    (hP : ∀ z, z ∈ P ↔ z.1 ∈ s ∧ z.2 ∈ A z.1) (f : β → ℝ) :
    ∑ᶠ x ∈ s, f x * (A x).ncard = ∑ᶠ z ∈ P, f z.1 := by
  classical
  rw [finsum_mem_eq_finite_toFinset_sum _ hs,
    finsum_mem_eq_finite_toFinset_sum _ (finite_of_forall_mem_iff hs hA hP),
    Finset.sum_finset_product _ hs.toFinset (fun x ↦ (hA x).toFinset) (by simp [hP])]
  congr with x
  simp [ncard_eq_toFinset_card _ (hA x), mul_comm]

lemma finsum_mem_le_finsum_mem_of_injOn {t : Set γ} (ht : t.Finite) {e : β → γ}
    (he : InjOn e s) (hst : MapsTo e s t) {f : β → ℝ} {g : γ → ℝ} (hg : ∀ y ∈ t, 0 ≤ g y)
    (h : ∀ x ∈ s, f x ≤ g (e x)) : ∑ᶠ x ∈ s, f x ≤ ∑ᶠ y ∈ t, g y := by
  classical
  have hs : s.Finite := Finite.of_finite_image (ht.subset hst.image_subset) he
  rw [finsum_mem_eq_finite_toFinset_sum _ hs, finsum_mem_eq_finite_toFinset_sum _ ht]
  calc
    _ ≤ ∑ x ∈ hs.toFinset, g (e x) :=
      Finset.sum_le_sum fun x hx ↦ h x (hs.mem_toFinset.mp hx)
    _ = ∑ y ∈ hs.toFinset.image e, g y :=
      (Finset.sum_image (by rwa [hs.coe_toFinset] : InjOn e (↑hs.toFinset : Set β))).symm
    _ ≤ _ := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun y hy _ ↦ hg y (ht.mem_toFinset.mp hy))
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact ht.mem_toFinset.mpr (hst (hs.mem_toFinset.mp hx))

end Pairs

lemma ncard_edgeSet_slice_one (H : Hypergraph α) :
    E(H.slice 1).ncard = {v | {v} ∈ E(H)}.ncard := by
  rw [← ncard_image_of_injective {v | {v} ∈ E(H)} singleton_injective]
  congr 1
  ext e
  simp only [mem_edgeSet_slice, ncard_eq_one, mem_image, mem_ofPred_eq]
  grind

variable {K K' : Hypergraph α} {X F : Set α} {u : α}

lemma isIndep_union_sdiff_singleton (hX : X ⊆ V(K)) (hF : F ∈ E(K.minimalFragments X))
    (hu : u ∈ F) : K.IsIndep (X ∪ F \ {u}) := by
  refine ⟨union_subset hX (sdiff_subset.trans ((subset_vertexSet_of_mem_edgeSet hF).trans
    sdiff_subset)), fun e he heX ↦ ?_⟩
  have hue := subset_of_mem_minimalFragments hF he (heX.trans (union_subset_union_right X
    sdiff_subset)) hu
  exact disjoint_left.1 (disjoint_of_mem_minimalFragments hF) hu (by simpa using heX hue)

lemma singleton_mem_minimalFragments_union_sdiff (hX : X ⊆ V(K))
    (hF : F ∈ E(K.minimalFragments X)) (hu : u ∈ F) :
    {u} ∈ E(K.minimalFragments (X ∪ F \ {u})) := by
  have hJ := isIndep_union_sdiff_singleton hX hF hu
  obtain ⟨e₀, he₀, rfl⟩ := exists_mem_sdiff_eq_of_mem_minimalFragments hF
  refine ⟨⟨e₀, he₀, ?_⟩, ?_⟩
  · ext v
    simp only [mem_sdiff, mem_union, mem_singleton_iff] at hu ⊢
    grind
  · rintro _ ⟨e, he, rfl⟩ heu
    rcases subset_singleton_iff_eq.1 heu with h | h
    · exact absurd (sdiff_eq_empty.1 h) (hJ.not_subset he)
    · exact h.ge

lemma setBernoulli_real_singleton_mul_pow_le [Countable α] (hV : V(K).Finite)
    (hF : F ∈ E(K.minimalFragments X)) (hu : u ∈ F) (p : unitInterval) :
    setBer(V(K), p).real {X} * p ^ (F.ncard - 1) ≤ setBer(V(K), p).real {X ∪ F \ {u}} := by
  have hFV : F ⊆ V(K) := (subset_vertexSet_of_mem_edgeSet hF).trans sdiff_subset
  rw [← ncard_sdiff_singleton_of_mem hu, setBernoulli_real_singleton_mul_pow hV
    (sdiff_subset.trans hFV) ((disjoint_of_mem_minimalFragments hF).mono_left sdiff_subset)]
  exact mul_le_of_le_one_right measureReal_nonneg
    (pow_le_one₀ (sub_nonneg.mpr p.2.2) (sub_le_self 1 p.2.1))

open scoped Classical in

noncomputable def elt (F : Set α) : Set α :=
  if h : F.Nonempty then {h.some} else ∅

lemma elt_subset (F : Set α) : elt F ⊆ F := by
  by_cases h : F.Nonempty
  · simpa [elt, h] using h.some_mem
  · simp [elt, h]

lemma exists_mem_elt_eq (h : F.Nonempty) : ∃ u ∈ F, elt F = {u} :=
  ⟨h.some, h.some_mem, by simp [elt, h]⟩

open scoped Classical in

noncomputable def edgeOf (K' : Hypergraph α) (X F : Set α) : Set α :=
  if h : ∃ e ∈ E(K'), F ⊆ e \ X ∧ e \ X ∈ E(K'.minimalFragments X) then h.choose else ∅

lemma edgeOf_spec (hF : F ∈ E(refinedFragments K K' X)) :
    edgeOf K' X F ∈ E(K') ∧ F ⊆ edgeOf K' X F \ X ∧
      edgeOf K' X F \ X ∈ E(K'.minimalFragments X) := by
  obtain ⟨-, T, hT, hFT⟩ := hF
  obtain ⟨e, he, rfl⟩ := exists_mem_sdiff_eq_of_mem_minimalFragments hT
  have h : ∃ e ∈ E(K'), F ⊆ e \ X ∧ e \ X ∈ E(K'.minimalFragments X) := ⟨e, he, hFT, hT⟩
  rw [edgeOf, dif_pos h]
  exact h.choose_spec

lemma sep_eq_of_mem_refinedFragments (hF : F ∈ E(refinedFragments K K' X)) :
    {x ∈ X ∪ F | x ∉ edgeOf K' X F \ F ∧
      ∀ f ∈ E(K'), f ⊆ X ∪ F ∪ edgeOf K' X F \ F → x ∈ f} = F := by
  obtain ⟨he, hFe, hT⟩ := edgeOf_spec hF
  exact sep_eq_of_subset_sdiff_mem_minimalFragments he hT hFe

noncomputable def switch (K' : Hypergraph α) : Set α × Set α → (Set α × Set α) × Set α
  | (X, F) => ((X ∪ F \ elt F, elt F), edgeOf K' X F \ F)

lemma union_sdiff_elt_union_elt (X F : Set α) : X ∪ F \ elt F ∪ elt F = X ∪ F := by
  rw [union_assoc, sdiff_union_of_subset (elt_subset F)]

lemma injOn_switch :
    InjOn (switch K') {(X, F) : Set α × Set α | F ∈ E(refinedFragments K K' X)} := by
  rintro ⟨X, F⟩ hF ⟨X', F'⟩ hF' h
  simp only [switch, Prod.mk.injEq] at h
  obtain ⟨⟨hJ, hS⟩, hD⟩ := h
  have hZ : X ∪ F = X' ∪ F' := by
    rw [← union_sdiff_elt_union_elt X F, ← union_sdiff_elt_union_elt X' F', hJ, hS]
  have hFF' : F = F' := by
    rw [← sep_eq_of_mem_refinedFragments hF, ← sep_eq_of_mem_refinedFragments hF', hZ, hD]
  subst hFF'
  rw [← (disjoint_of_mem_minimalFragments hF.1).sdiff_eq_right,
    ← (disjoint_of_mem_minimalFragments hF'.1).sdiff_eq_right, ← union_sdiff_right, hZ,
    union_sdiff_right]

def refinedPairs (K K' : Hypergraph α) (t : ℕ) : Set (Set α × Set α) :=
  {(X, F) : Set α × Set α | X ∈ K.indepSets ∧ F ∈ E((refinedFragments K K' X).slice t)}

def singletonPairs (K : Hypergraph α) : Set (Set α × Set α) :=
  {(J, S) : Set α × Set α | J ∈ K.indepSets ∧ S ∈ E((K.minimalFragments J).slice 1)}

lemma mapsTo_switch (hV : V(K).Finite) (hK' : E(K') ⊆ E(K)) {k t : ℕ}
    (hk : ∀ e ∈ E(K'), e.ncard ≤ k) (ht : 1 ≤ t) :
    MapsTo (switch K') (refinedPairs K K' t)
      (singletonPairs K ×ˢ {T | T ⊆ V(K) ∧ T.ncard ≤ k - t}) := by
  rintro ⟨X, F⟩ ⟨hX, hF, hFt : F.ncard = t⟩
  obtain ⟨u, hu, hFu⟩ := exists_mem_elt_eq (nonempty_of_ncard_ne_zero (by grind : F.ncard ≠ 0))
  obtain ⟨he, hFe, -⟩ := edgeOf_spec hF
  have heV : edgeOf K' X F ⊆ V(K) := subset_vertexSet_of_mem_edgeSet (hK' he)
  simp only [switch, hFu]
  refine ⟨⟨isIndep_union_sdiff_singleton hX.1 hF.1 hu,
    singleton_mem_minimalFragments_union_sdiff hX.1 hF.1 hu, ncard_singleton u⟩,
    sdiff_subset.trans heV, ?_⟩
  rw [ncard_sdiff (hFe.trans sdiff_subset) (hV.subset (hFe.trans (sdiff_subset.trans heV))),
    hFt]
  grw [hk _ he]

theorem switching [Countable α] {K K' : Hypergraph α} (hV : V(K).Finite) (p : unitInterval)
    {q : ℝ} {k t : ℕ} (hq₀ : 0 ≤ q) (hK' : E(K') ⊆ E(K)) (hk : ∀ e ∈ E(K'), e.ncard ≤ k)
    (ht : 1 ≤ t) :
    p ^ (t - 1) * ∑ᶠ X ∈ K.indepSets,
        setBer(V(K), p).real {X} * (q ^ t * E((refinedFragments K K' X).slice t).ncard) ≤
      q ^ (t - 1) * {T | T ⊆ V(K) ∧ T.ncard ≤ k - t}.ncard *
        ∑ᶠ J ∈ K.indepSets,
          setBer(V(K), p).real {J} * (q * {v | {v} ∈ E(K.minimalFragments J)}.ncard) := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by grind⟩
  rw [Nat.add_sub_cancel]
  have hI : K.indepSets.Finite := hV.finite_subsets.subset fun _ hJ ↦ hJ.1
  have hD : {T | T ⊆ V(K) ∧ T.ncard ≤ k - (s + 1)}.Finite :=
    hV.finite_subsets.subset fun _ hT ↦ hT.1
  have hQ : (singletonPairs K).Finite :=
    finite_of_forall_mem_iff (A := fun J ↦ E((K.minimalFragments J).slice 1)) hI
      (fun J ↦ finite_edgeSet (hV.subset sdiff_subset)) (fun ⟨J, S⟩ ↦ .rfl)
  calc
    _ = ∑ᶠ X ∈ K.indepSets, q ^ (s + 1) * (setBer(V(K), p).real {X} * p ^ s) *
          E((refinedFragments K K' X).slice (s + 1)).ncard := by
      rw [mul_finsum_mem]
      refine finsum_mem_congr rfl fun X _ ↦ ?_
      ring
    _ = ∑ᶠ z ∈ refinedPairs K K' (s + 1), q ^ (s + 1) * (setBer(V(K), p).real {z.1} * p ^ s) :=
      finsum_mem_mul_ncard hI (fun X ↦ finite_edgeSet (hV.subset sdiff_subset))
        (fun ⟨X, F⟩ ↦ .rfl) _
    _ ≤ ∑ᶠ y ∈ singletonPairs K ×ˢ {T | T ⊆ V(K) ∧ T.ncard ≤ k - (s + 1)},
          q ^ (s + 1) * setBer(V(K), p).real {y.1.1} := by
      refine finsum_mem_le_finsum_mem_of_injOn (hQ.prod hD)
        (injOn_switch.mono (s₁ := refinedPairs K K' (s + 1)) fun _ hz ↦ hz.2.1)
        (mapsTo_switch hV hK' hk (by grind))
        (fun _ _ ↦ by positivity) ?_
      rintro ⟨X, F⟩ ⟨-, hF, hFt : F.ncard = s + 1⟩
      obtain ⟨u, hu, hFu⟩ := exists_mem_elt_eq (nonempty_of_ncard_ne_zero (by grind : F.ncard ≠ 0))
      have hw := setBernoulli_real_singleton_mul_pow_le hV hF.1 hu p
      rw [hFt, Nat.add_sub_cancel] at hw
      simp only [switch, hFu]
      gcongr
    _ = ∑ᶠ w ∈ singletonPairs K, q ^ (s + 1) * setBer(V(K), p).real {w.1} *
          {T | T ⊆ V(K) ∧ T.ncard ≤ k - (s + 1)}.ncard :=
      (finsum_mem_mul_ncard hQ (fun _ ↦ hD) (fun _ ↦ mem_prod)
        fun w ↦ q ^ (s + 1) * setBer(V(K), p).real {w.1}).symm
    _ = ∑ᶠ J ∈ K.indepSets, q ^ (s + 1) * setBer(V(K), p).real {J} *
          {T | T ⊆ V(K) ∧ T.ncard ≤ k - (s + 1)}.ncard * E((K.minimalFragments J).slice 1).ncard :=
      (finsum_mem_mul_ncard (A := fun J ↦ E((K.minimalFragments J).slice 1)) hI
        (fun J ↦ finite_edgeSet (hV.subset sdiff_subset)) (fun ⟨J, S⟩ ↦ .rfl)
        fun J ↦ q ^ (s + 1) * setBer(V(K), p).real {J} *
          {T | T ⊆ V(K) ∧ T.ncard ≤ k - (s + 1)}.ncard).symm
    _ = _ := by
      rw [mul_finsum_mem]
      refine finsum_mem_congr rfl fun J _ ↦ ?_
      rw [ncard_edgeSet_slice_one]
      ring

end HypergraphContainers.Sprinkle
end

-- HypergraphContainers.Sprinkle.SingletonEdges
section

open MeasureTheory ProbabilityTheory Set

lemma neg_two_mul_le_log_one_sub {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ : δ ≤ 1 / 2) :
    -(2 * δ) ≤ Real.log (1 - δ) := by
  have h : (1 - δ)⁻¹ ≤ 1 + 2 * δ := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith
  linarith [Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 1 - δ)]

namespace HypergraphContainers.Sprinkle

open Hypergraph

variable {α : Type*} {G : Hypergraph α} {p : unitInterval} {δ : ℝ}

lemma one_sub_pow_mul_setBernoulli_real_indepSets_le [Countable α] (hV : V(G).Finite)
    (hp₀ : 0 < (p : ℝ))
    (hhc : ∀ L, G.IsIndep L → (1 - δ) ^ L.ncard * p ^ L.ncard * setBer(V(G), p).real G.indepSets ≤
      setBer(V(G), p).real {J ∈ G.indepSets | L ⊆ J})
    {U : Set α} (hU : G.IsIndep U) :
    (1 - δ) ^ U.ncard * setBer(V(G), p).real G.indepSets ≤
      (1 - p) ^ {v | {v} ∈ E(G.sdiff U)}.ncard := by
  have h := hhc U hU
  rw [setBernoulli_real_sep_indepSets_eq_pow_mul hV hU.subset_vertexSet, ← sdiff_vertexSet] at h
  refine le_of_mul_le_mul_left ?_ (pow_pos hp₀ U.ncard)
  grw [← setBernoulli_real_indepSets_le_one_sub_pow hV.sdiff]
  linarith

lemma ncard_setOf_singleton_mem_sdiff_le [Countable α] {G : Hypergraph α} (hV : V(G).Finite)
    {p : unitInterval} {δ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hδ₀ : 0 < δ) (hδ : δ ≤ 1 / 2)
    (hG2 : ∀ e ∈ E(G), 2 ≤ e.ncard)
    (hhc : ∀ L, G.IsIndep L → (1 - δ) ^ L.ncard * p ^ L.ncard * setBer(V(G), p).real G.indepSets ≤
      setBer(V(G), p).real {J ∈ G.indepSets | L ⊆ J})
    {U : Set α} (hU : G.IsIndep U) :
    {v | {v} ∈ E(G.sdiff U)}.ncard ≤ δ * V(G).ncard + 2 * δ / p * U.ncard := by
  rw [← unitInterval.coe_pos] at hp₀
  rw [← unitInterval.coe_lt_one] at hp₁
  have hZ := setBernoulli_real_indepSets_pos hV (fun h ↦ by simpa using hG2 ∅ h) hp₁
  have h := Real.log_le_log (mul_pos (pow_pos (by linarith) _) hZ)
    (one_sub_pow_mul_setBernoulli_real_indepSets_le hV hp₀ hhc hU)
  rw [Real.log_mul (pow_ne_zero _ (by linarith)) hZ.ne', Real.log_pow, Real.log_pow] at h
  rw [div_mul_eq_mul_div, ← sub_le_iff_le_add', le_div_iff₀ hp₀]
  rcases le_total ({v | {v} ∈ E(G.sdiff U)}.ncard : ℝ) (δ * V(G).ncard) with hσ | hσ
  · nlinarith [mul_le_mul_of_nonneg_right hσ hp₀.le]
  · nlinarith [mul_le_mul_of_nonneg_left (neg_two_mul_le_log_one_sub hδ₀.le hδ)
      (Nat.cast_nonneg (α := ℝ) U.ncard), mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (sub_pos.2 hp₁)) (sub_nonneg.2 hσ),
      mul_log_one_sub_le_log_setBernoulli_real_indepSets hV hp₀ hp₁ hG2 hhc]

end HypergraphContainers.Sprinkle

end

-- HypergraphContainers.Sprinkle.Round
section

open MeasureTheory ProbabilityTheory Set

namespace Hypergraph

variable {α : Type*} {G : Hypergraph α} {T U X : Set α}

lemma IsIndep.empty_notMem_edgeSet_sdiff (hU : G.IsIndep U) : ∅ ∉ E(G.sdiff U) :=
  fun ⟨_, he, heU⟩ ↦ hU.not_subset he (sdiff_eq_empty.1 heU)

lemma mem_edgeSet_sdiff_of_mem_minimalFragments_sdiff
    (hT : T ∈ E((G.sdiff U).minimalFragments X)) : T ∈ E(G.sdiff (X ∪ U)) := by
  obtain ⟨_, ⟨e, he, rfl⟩, rfl⟩ := exists_mem_sdiff_eq_of_mem_minimalFragments hT
  exact ⟨e, he, by rw [sdiff_sdiff, union_comm]⟩

end Hypergraph

namespace HypergraphContainers.Sprinkle

open Hypergraph

variable {α : Type*} {G G' K : Hypergraph α} {p : unitInterval} {q δ : ℝ} {U X : Set α} {k k' : ℕ}

lemma sum_coeff_le {n : ℕ} (hkk' : k' < k) (hd6 : 6 * (k - k') ≤ 3 * k + 3)
    (hnk : (n + 1) ^ (k - k' - 1) ≤ 2 ^ (k - 1)) :
    ∑ t ∈ Finset.Icc (k' + 1) k, (1 / 32 : ℝ) ^ (t - 1) * (n + 1) ^ (k - t) ≤ 4 / 2 ^ k := by
  have hterm : ∀ t ∈ Finset.Icc (k' + 1) k,
      (1 / 32 : ℝ) ^ (t - 1) * (n + 1) ^ (k - t) ≤ (1 / 32) ^ k' * 2 ^ (k - 1) := by
    intro t ht
    obtain ⟨ht₁, ht₂⟩ := Finset.mem_Icc.1 ht
    refine mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) ?_
      (by positivity) (by positivity)
    grw [pow_le_pow_right₀ (by simp : (1 : ℝ) ≤ n + 1) (by omega : k - t ≤ k - k' - 1)]
    exact_mod_cast hnk
  grw [Finset.sum_le_card_nsmul _ _ _ hterm, Nat.card_Icc, nsmul_eq_mul,
    (by omega : k + 1 - (k' + 1) = k - k')]
  have h32 : (1 / 32 : ℝ) ^ k' = 1 / 2 ^ (5 * k') := by
    rw [div_pow, one_pow, pow_mul]
    norm_num
  calc ((k - k' : ℕ) : ℝ) * ((1 / 32) ^ k' * 2 ^ (k - 1))
      ≤ 2 ^ (k - k') * ((1 / 32) ^ k' * 2 ^ (k - 1)) := by
        gcongr
        exact_mod_cast Nat.lt_two_pow_self.le
    _ = 2 ^ (k - k' + (k - 1) + k) / 2 ^ (5 * k') / 2 ^ k := by
        rw [h32, pow_add, pow_add]
        field_simp
    _ ≤ 2 ^ (2 + 5 * k') / 2 ^ (5 * k') / 2 ^ k := by
        gcongr ?_ / _ / _
        exact pow_le_pow_right₀ (by norm_num) (by omega)
    _ = 4 / 2 ^ k := by
        rw [pow_add]
        field_simp
        norm_num

lemma finsum_mem_le_finsum_mem {β : Type*} {s : Set β} (hs : s.Finite) {f g : β → ℝ}
    (h : ∀ x ∈ s, f x ≤ g x) : ∑ᶠ x ∈ s, f x ≤ ∑ᶠ x ∈ s, g x := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hs, finsum_mem_eq_finite_toFinset_sum _ hs]
  exact Finset.sum_le_sum fun x hx ↦ h x (hs.mem_toFinset.1 hx)

lemma finite_indepSets (hV : V(K).Finite) : K.indepSets.Finite :=
  hV.finite_subsets.subset fun _ hX ↦ IsIndep.subset_vertexSet hX

lemma weight_slice (hG : E(G).Finite) (q : ℝ) (t : ℕ) :
    (G.slice t).weight q = q ^ t * E(G.slice t).ncard := by
  have hfin : E(G.slice t).Finite := hG.subset fun _ he ↦ (mem_edgeSet_slice.1 he).1
  rw [weight, finsum_mem_congr (g := fun _ ↦ q ^ t) rfl
    fun e he ↦ by rw [(mem_edgeSet_slice.1 he).2], finsum_mem_eq_finite_toFinset_sum _ hfin,
    Finset.sum_const, nsmul_eq_mul, ncard_eq_toFinset_card _ hfin, mul_comm]

lemma ncard_le_of_mem_refinedFragments (hV : V(K).Finite) (hG' : E(G') ⊆ E(K))
    (hk : ∀ e ∈ E(G'), e.ncard ≤ k) {T : Set α} (hT : T ∈ E(refinedFragments K G' X)) :
    T.ncard ≤ k := by
  obtain ⟨-, T', hT', hTT'⟩ := hT
  obtain ⟨e, he, rfl⟩ := exists_mem_sdiff_eq_of_mem_minimalFragments hT'
  grw [ncard_le_ncard (hTT'.trans sdiff_subset)
    (hV.subset (subset_vertexSet_of_mem_edgeSet (hG' he))), hk e he]

lemma weight_restrict_refinedFragments_le (hV : V(K).Finite) (hq₀ : 0 ≤ q)
    (hG' : E(G') ⊆ E(K)) (hk : ∀ e ∈ E(G'), e.ncard ≤ k) (X : Set α) :
    ((refinedFragments K G' X).restrict {e | k' < e.ncard}).weight q ≤
      ∑ t ∈ Finset.Icc (k' + 1) k, q ^ t * E((refinedFragments K G' X).slice t).ncard := by
  have hE : E(refinedFragments K G' X).Finite := finite_edgeSet (hV.subset sdiff_subset)
  have hE' : E((refinedFragments K G' X).restrict {e | k' < e.ncard}).Finite :=
    hE.subset fun _ he ↦ (mem_edgeSet_restrict.1 he).1
  have hsize : ∀ e ∈ E((refinedFragments K G' X).restrict {e | k' < e.ncard}),
      e.ncard ∈ Finset.Icc (k' + 1) k := by
    rintro e ⟨he, hek'⟩
    exact Finset.mem_Icc.2 ⟨hek', ncard_le_of_mem_refinedFragments hV hG' hk he⟩
  rw [← sum_weight_slice hE' hsize]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  rw [weight_slice hE']
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hq₀ t)
  have hsub : E(((refinedFragments K G' X).restrict {e | k' < e.ncard}).slice t) ⊆
      E((refinedFragments K G' X).slice t) := by
    rintro e ⟨⟨he, -⟩, het⟩
    exact ⟨he, het⟩
  exact_mod_cast ncard_le_ncard hsub (hE.subset fun _ he ↦ (mem_edgeSet_slice.1 he).1)

variable [Countable α]

lemma finsum_mem_indepSets_mul_add_le (hV : V(K).Finite) (p : unitInterval) {c₀ c₁ : ℝ}
    (hc₁ : 0 ≤ c₁) :
    ∑ᶠ X ∈ K.indepSets, setBer(V(K), p).real {X} * (c₀ + c₁ * X.ncard) ≤
      (c₀ + c₁ * (p * V(K).ncard)) * setBer(V(K), p).real K.indepSets := by
  rw [finsum_mem_congr rfl fun X _ ↦ (by ring : setBer(V(K), p).real {X} * (c₀ + c₁ * X.ncard) =
      setBer(V(K), p).real {X} * c₀ + c₁ * (X.ncard * setBer(V(K), p).real {X})),
    finsum_mem_add_distrib (finite_indepSets hV), ← finsum_mem_mul, ← mul_finsum_mem,
    ← setBernoulli_real_eq_finsum hV]
  grw [finsum_mem_indepSets_ncard_mul_setBernoulli_real_le hV]
  exact le_of_eq (by ring)

lemma exists_isIndep_le_of_finsum_le (hV : V(K).Finite) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hK : ∅ ∉ E(K)) {f : Set α → ℝ} {B : ℝ}
    (h : ∑ᶠ X ∈ K.indepSets, setBer(V(K), p).real {X} * f X ≤
      B * setBer(V(K), p).real K.indepSets) :
    ∃ X, K.IsIndep X ∧ f X ≤ B := by
  have hfin := finite_indepSets hV
  rw [setBernoulli_real_eq_finsum hV, mul_finsum_mem, finsum_mem_eq_finite_toFinset_sum _ hfin,
    finsum_mem_eq_finite_toFinset_sum _ hfin] at h
  have h₀ : K.IsIndep ∅ := ⟨empty_subset _, fun e he heI ↦ hK (subset_empty_iff.1 heI ▸ he)⟩
  obtain ⟨X, hX, hXB⟩ := Finset.exists_le_of_sum_le ⟨∅, hfin.mem_toFinset.2 h₀⟩ h
  rw [hfin.mem_toFinset] at hX
  have hp₁' : (p : ℝ) < 1 := hp₁
  have hpos : 0 < setBer(V(K), p).real {X} := by
    rw [setBernoulli_real_singleton p (IsIndep.subset_vertexSet hX) hV]
    exact mul_pos (pow_pos hp₀ _) (pow_pos (sub_pos.2 hp₁') _)
  exact ⟨X, hX, le_of_mul_le_mul_left (hXB.trans_eq (mul_comm _ _)) hpos⟩

lemma ncard_setOf_singleton_mem_minimalFragments_le (hV : V(G).Finite) (hp₀ : 0 < p)
    (hp₁ : p < 1) (hδ₀ : 0 < δ) (hδ : δ ≤ 1 / 2) (hG2 : ∀ e ∈ E(G), 2 ≤ e.ncard)
    (hhc : ∀ L, G.IsIndep L → (1 - δ) ^ L.ncard * p ^ L.ncard * setBer(V(G), p).real G.indepSets ≤
      setBer(V(G), p).real {J ∈ G.indepSets | L ⊆ J})
    (hU : G.IsIndep U) (hX : (G.sdiff U).IsIndep X) :
    {v | {v} ∈ E((G.sdiff U).minimalFragments X)}.ncard ≤
      δ * V(G).ncard + 2 * δ / p * (U.ncard + X.ncard) := by
  have hsub : {v | {v} ∈ E((G.sdiff U).minimalFragments X)} ⊆ {v | {v} ∈ E(G.sdiff (X ∪ U))} :=
    fun _ hv ↦ mem_edgeSet_sdiff_of_mem_minimalFragments_sdiff hv
  have hδp : 0 ≤ 2 * δ / p := div_nonneg (by linarith) (unitInterval.nonneg p)
  have hXU : ((X ∪ U).ncard : ℝ) ≤ U.ncard + X.ncard := by
    exact_mod_cast (ncard_union_le X U).trans_eq (add_comm _ _)
  grw [ncard_le_ncard hsub (hV.subset fun v (hv : ({v} : Set α) ∈ E(G.sdiff (X ∪ U))) ↦
      (subset_vertexSet_of_mem_edgeSet hv (mem_singleton v)).1),
    ncard_setOf_singleton_mem_sdiff_le hV hp₀ hp₁ hδ₀ hδ hG2 hhc
      ((isIndep_sdiff_iff hU.subset_vertexSet).1 hX).2, hXU]

lemma finsum_mem_indepSets_mul_weight_le (hV : V(K).Finite) (hp₀ : 0 < p) (hq₀ : 0 ≤ q)
    (hpq : (p : ℝ) = 32 * q) (hkk' : k' < k) (hd6 : 6 * (k - k') ≤ 3 * k + 3)
    (hnk : (V(K).ncard + 1) ^ (k - k' - 1) ≤ 2 ^ (k - 1)) (hG' : E(G') ⊆ E(K))
    (hk : ∀ e ∈ E(G'), e.ncard ≤ k) :
    ∑ᶠ X ∈ K.indepSets, setBer(V(K), p).real {X} *
        ((refinedFragments K G' X).restrict {e | k' < e.ncard}).weight q ≤
      4 / 2 ^ k * ∑ᶠ J ∈ K.indepSets,
        setBer(V(K), p).real {J} * (q * {v | {v} ∈ E(K.minimalFragments J)}.ncard) := by
  have hfin := finite_indepSets hV
  have hS₁ : 0 ≤ ∑ᶠ J ∈ K.indepSets,
      setBer(V(K), p).real {J} * (q * {v | {v} ∈ E(K.minimalFragments J)}.ncard) :=
    finsum_nonneg fun _ ↦ finsum_nonneg fun _ ↦ mul_nonneg measureReal_nonneg (by positivity)
  have hswitch : ∀ t ∈ Finset.Icc (k' + 1) k, ∑ X ∈ hfin.toFinset, setBer(V(K), p).real {X} *
      (q ^ t * E((refinedFragments K G' X).slice t).ncard) ≤
        (1 / 32) ^ (t - 1) * (V(K).ncard + 1) ^ (k - t) * ∑ᶠ J ∈ K.indepSets,
          setBer(V(K), p).real {J} * (q * {v | {v} ∈ E(K.minimalFragments J)}.ncard) := by
    intro t ht
    have h := switching hV p hq₀ hG' hk (by grind : 1 ≤ t)
    rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at h
    have hcard : ({T | T ⊆ V(K) ∧ T.ncard ≤ k - t}.ncard : ℝ) ≤ (V(K).ncard + 1) ^ (k - t) := by
      exact_mod_cast ncard_setOf_subset_ncard_le_le hV (k - t)
    have hq : q ^ (t - 1) = p ^ (t - 1) * (1 / 32) ^ (t - 1) := by
      rw [← mul_pow]
      congr 1
      linarith
    refine le_of_mul_le_mul_left (h.trans ?_) (pow_pos hp₀ (t - 1))
    rw [hq, mul_assoc, mul_assoc, mul_assoc]
    gcongr
    exact pow_nonneg (unitInterval.nonneg p) _
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  grw [Finset.sum_le_sum fun X _ ↦ mul_le_mul_of_nonneg_left
    (weight_restrict_refinedFragments_le hV hq₀ hG' hk X) measureReal_nonneg]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  grw [Finset.sum_le_sum hswitch, ← Finset.sum_mul, sum_coeff_le hkk' hd6 hnk]

theorem exists_round (hV : V(G).Finite) (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hpq : (p : ℝ) = 32 * q) (hδ₀ : 0 < δ) (hδ : δ ≤ 1 / 2) (hkk' : k' < k)
    (hd6 : 6 * (k - k') ≤ 3 * k + 3) (hnk : (V(G).ncard + 1) ^ (k - k' - 1) ≤ 2 ^ (k - 1))
    (hG2 : ∀ e ∈ E(G), 2 ≤ e.ncard)
    (hhc : ∀ L, G.IsIndep L → (1 - δ) ^ L.ncard * p ^ L.ncard * setBer(V(G), p).real G.indepSets ≤
      setBer(V(G), p).real {J ∈ G.indepSets | L ⊆ J})
    (hU : G.IsIndep U) {Ψ : ℝ} (hΨ : U.ncard ≤ Ψ) (hG' : E(G') ⊆ E(G.sdiff U))
    (hk : ∀ e ∈ E(G'), e.ncard ≤ k) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ X, (G.sdiff U).IsIndep X ∧
      ((refinedFragments (G.sdiff U) G' X).restrict {e | k' < e.ncard}).weight q + κ * X.ncard ≤
        4 / 2 ^ k * (q * (3 * δ * V(G).ncard + 2 * δ / p * Ψ)) + κ * (p * V(G).ncard) := by
  have hVK : V(G.sdiff U).Finite := hV.subset sdiff_subset
  have hcardℕ : V(G.sdiff U).ncard ≤ V(G).ncard := ncard_le_ncard sdiff_subset hV
  have hcard : (V(G.sdiff U).ncard : ℝ) ≤ V(G).ncard := by exact_mod_cast hcardℕ
  have hp : (0 : ℝ) < p := hp₀
  have hδp : 0 ≤ 2 * δ / p := div_nonneg (by linarith) hp.le
  have hS₁ : ∑ᶠ J ∈ (G.sdiff U).indepSets, setBer(V(G.sdiff U), p).real {J} *
        (q * {v | {v} ∈ E((G.sdiff U).minimalFragments J)}.ncard) ≤
      q * (3 * δ * V(G).ncard + 2 * δ / p * Ψ) *
        setBer(V(G.sdiff U), p).real (G.sdiff U).indepSets := by
    grw [finsum_mem_le_finsum_mem (finite_indepSets hVK)
      (g := fun J ↦ setBer(V(G.sdiff U), p).real {J} *
        (q * (δ * V(G).ncard + 2 * δ / p * Ψ) + q * (2 * δ / p) * J.ncard)) fun J hJ ↦ ?_,
      finsum_mem_indepSets_mul_add_le hVK p (by positivity)]
    · have : q * (2 * δ / p) * (p * V(G.sdiff U).ncard) = 2 * q * δ * V(G.sdiff U).ncard := by
        field_simp
      refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
      nlinarith [mul_le_mul_of_nonneg_left hcard (by positivity : 0 ≤ 2 * q * δ)]
    · refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
      grw [ncard_setOf_singleton_mem_minimalFragments_le hV hp₀ hp₁ hδ₀ hδ hG2 hhc hU hJ, hΨ]
      exact le_of_eq (by ring)
  refine exists_isIndep_le_of_finsum_le hVK hp₀ hp₁ hU.empty_notMem_edgeSet_sdiff ?_
  rw [finsum_mem_congr rfl fun X _ ↦ (by ring : setBer(V(G.sdiff U), p).real {X} *
      (((refinedFragments (G.sdiff U) G' X).restrict {e | k' < e.ncard}).weight q + κ * X.ncard) =
      setBer(V(G.sdiff U), p).real {X} *
        ((refinedFragments (G.sdiff U) G' X).restrict {e | k' < e.ncard}).weight q +
      setBer(V(G.sdiff U), p).real {X} * (0 + κ * X.ncard)),
    finsum_mem_add_distrib (finite_indepSets hVK)]
  grw [finsum_mem_indepSets_mul_weight_le hVK hp₀ hq₀.le hpq hkk' hd6
      ((Nat.pow_le_pow_left (Nat.add_le_add_right hcardℕ 1) _).trans hnk) hG' hk,
    hS₁, finsum_mem_indepSets_mul_add_le hVK p hκ, hcard]
  exact le_of_eq (by ring)

end HypergraphContainers.Sprinkle
end

-- HypergraphContainers.Sprinkle.Iterate
section

open MeasureTheory ProbabilityTheory Set

namespace HypergraphContainers.Sprinkle

open Hypergraph

variable {α : Type*} {G G' K : Hypergraph α} {p : unitInterval} {q δ : ℝ} {U : Set α}

lemma refinedFragments_covers (hE : E(K).Finite) (hG' : E(G') ⊆ E(K)) (X : Set α) :
    (refinedFragments K G' X).Covers G' := by
  intro e he
  obtain ⟨T', hT', hT'e⟩ := exists_mem_minimalFragments_subset (hE.subset hG') he X
  obtain ⟨f, hf, rfl⟩ := exists_mem_sdiff_eq_of_mem_minimalFragments hT'
  obtain ⟨T, hT, hTf⟩ := exists_mem_minimalFragments_subset hE (hG' hf) X
  exact ⟨T, ⟨hT, f \ X, hT', subset_sdiff.2 ⟨hTf, disjoint_of_mem_minimalFragments hT⟩⟩,
    (subset_sdiff.2 ⟨hTf, disjoint_of_mem_minimalFragments hT⟩).trans hT'e⟩

lemma six_mul_sub_nextk_le {L k : ℕ} (hL : 3 ≤ L) (hk : 1 ≤ k) :
    6 * (k - nextk L k) ≤ 3 * k + 3 := by
  have := Nat.div_le_div_left (a := k - 1) hL (by norm_num)
  rw [sub_nextk hk]
  omega

lemma pow_sub_nextk_sub_one_le {L k n : ℕ} (hk : 1 ≤ k) (hLn : n + 1 ≤ 2 ^ L) :
    (n + 1) ^ (k - nextk L k - 1) ≤ 2 ^ (k - 1) := by
  rw [sub_nextk hk, add_tsub_cancel_left]
  grw [hLn, ← pow_mul, Nat.mul_div_le]
  norm_num

lemma bot_covers_of_ncard_le_zero (hV : V(G).Finite) (hU : G.IsIndep U)
    (hG' : E(G') ⊆ E(G.sdiff U)) (hk : ∀ e ∈ E(G'), e.ncard ≤ 0) :
    (⊥ : Hypergraph α).Covers G' := by
  intro e he
  have he' := hG' he
  rw [(ncard_eq_zero (hV.subset ((subset_vertexSet_of_mem_edgeSet he').trans sdiff_subset))).1
    (Nat.le_zero.1 (hk e he))] at he'
  exact absurd he' hU.empty_notMem_edgeSet_sdiff

variable [Countable α]

theorem exists_cover_of_iterate (hV : V(G).Finite) (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q)
    (hpq : (p : ℝ) = 32 * q) (hδ₀ : 0 < δ) (hδ : δ ≤ 1 / 2) {L : ℕ} (hL : 3 ≤ L)
    (hLV : V(G).ncard + 1 ≤ 2 ^ L) (hG2 : ∀ e ∈ E(G), 2 ≤ e.ncard)
    (hhc : ∀ L, G.IsIndep L → (1 - δ) ^ L.ncard * p ^ L.ncard * setBer(V(G), p).real G.indepSets ≤
      setBer(V(G), p).real {J ∈ G.indepSets | L ⊆ J})
    {m k : ℕ} (hm : (nextk L)^[m] k = 0) (hU : G.IsIndep U) {Ψ : ℝ} (hΨ : U.ncard ≤ Ψ)
    (hΨ₀ : 0 ≤ Ψ) (hG' : E(G') ⊆ E(G.sdiff U)) (hk : ∀ e ∈ E(G'), e.ncard ≤ k) :
    ∃ F : Hypergraph α, V(F) ⊆ V(G) ∧ (∀ e ∈ E(F), e.Nonempty) ∧ F.Covers G' ∧
      F.weight q ≤ 20 * m * (q * δ * V(G).ncard) + (4 - 4 / 2 ^ k) * (2 * q * δ / p) * Ψ := by
  have hp : (0 : ℝ) < p := hp₀
  have hδp : 0 ≤ 2 * q * δ / p := by positivity
  induction m generalizing k U Ψ G' with
  | zero =>
    rw [Function.iterate_zero_apply] at hm
    subst hm
    exact ⟨⊥, by simp, by simp, bot_covers_of_ncard_le_zero hV hU hG' hk, by norm_num⟩
  | succ m ih =>
    obtain rfl | hk₁ := Nat.eq_zero_or_pos k
    · exact ⟨⊥, by simp, by simp, bot_covers_of_ncard_le_zero hV hU hG' hk, by norm_num; positivity⟩
    rw [Function.iterate_succ_apply] at hm
    have hκ : 0 ≤ (4 - 4 / 2 ^ nextk L k) * (2 * q * δ / p) :=
      mul_nonneg (sub_nonneg.2 (div_le_self (by norm_num) (one_le_pow₀ (by norm_num)))) hδp
    obtain ⟨X, hX, hXw⟩ := exists_round hV hp₀ hp₁ hq₀ hpq hδ₀ hδ (nextk_lt hk₁)
      (six_mul_sub_nextk_le hL hk₁) (pow_sub_nextk_sub_one_le hk₁ hLV) hG2 hhc hU hΨ hG' hk hκ
    have hXU : ((X ∪ U).ncard : ℝ) ≤ Ψ + X.ncard := by
      grw [← hΨ]
      exact_mod_cast (ncard_union_le X U).trans_eq (add_comm _ _)
    obtain ⟨F, hFV, hFne, hFcov, hFw⟩ := ih hm ((isIndep_sdiff_iff hU.subset_vertexSet).1 hX).2
      hXU (by positivity)
      (G' := (refinedFragments (G.sdiff U) G' X).restrict {e | e.ncard ≤ nextk L k})
      (fun _ he ↦ mem_edgeSet_sdiff_of_mem_minimalFragments_sdiff he.1.1) fun _ he ↦ he.2
    have hKV : V((refinedFragments (G.sdiff U) G' X).restrict {e | nextk L k < e.ncard}) ⊆ V(G) :=
      sdiff_subset.trans sdiff_subset
    refine ⟨F ⊔ (refinedFragments (G.sdiff U) G' X).restrict {e | nextk L k < e.ncard},
      union_subset hFV hKV, ?_, ?_, ?_⟩
    · rintro e (he | ⟨-, he⟩)
      · exact hFne e he
      · exact nonempty_of_ncard_ne_zero (by grind)
    · intro e he
      obtain ⟨T, hT, hTe⟩ :=
        refinedFragments_covers (finite_edgeSet (hV.subset sdiff_subset)) hG' X e he
      obtain hTk | hTk := le_or_gt T.ncard (nextk L k)
      · obtain ⟨f, hf, hfT⟩ := hFcov T ⟨hT, hTk⟩
        exact ⟨f, .inl hf, hfT.trans hTe⟩
      · exact ⟨T, .inr ⟨hT, hTk⟩, hTe⟩
    grw [weight_sup_le (finite_edgeSet (hV.subset hFV)) (finite_edgeSet (hV.subset hKV)) hq₀.le,
      hFw]
    have h2k : 2 * (4 / 2 ^ k : ℝ) ≤ 4 / 2 ^ nextk L k := by
      have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (nextk_lt hk₁ : nextk L k + 1 ≤ k)
      rw [pow_succ] at this
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have h4k : (4 / 2 ^ k : ℝ) ≤ 4 := div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
    have h4k' : (0 : ℝ) ≤ 4 / 2 ^ nextk L k := by positivity
    have hκp : (4 - 4 / 2 ^ nextk L k) * (2 * q * δ / p) * (p * V(G).ncard) =
        2 * (4 - 4 / 2 ^ nextk L k) * (q * δ * V(G).ncard) := by
      field_simp
    push_cast
    linear_combination hXw + hκp +
      mul_nonpos_of_nonpos_of_nonneg (by linarith : 2 * (4 / 2 ^ k : ℝ) - 4 / 2 ^ nextk L k ≤ 0)
        (mul_nonneg hδp hΨ₀) +
      mul_nonpos_of_nonpos_of_nonneg
        (by linarith : 3 * (4 / 2 ^ k : ℝ) - 2 * (4 / 2 ^ nextk L k) - 12 ≤ 0)
        (by positivity : 0 ≤ q * δ * V(G).ncard)

end HypergraphContainers.Sprinkle
end

-- HypergraphContainers.Sprinkle.Cover
section

open MeasureTheory ProbabilityTheory Set

namespace HypergraphContainers.Sprinkle

open Hypergraph

variable {α : Type*}

noncomputable def roundCount (n r : ℕ) : ℕ :=
  ⌈((Nat.log 2 (n + 1) + 3 : ℕ) : ℝ) * Real.log (r + 1)⌉₊ + 1

lemma one_le_roundCount (n r : ℕ) : 1 ≤ roundCount n r := Nat.le_add_left _ _

lemma log_succ_le_two_mul_log {n : ℕ} (hn : 2 ≤ n) : Real.log (n + 1) ≤ 2 * Real.log n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [← Real.log_rpow (by linarith)]
  exact Real.log_le_log (by positivity) (by norm_num; nlinarith)

lemma roundCount_le_mul_log {n r : ℕ} (hn : 2 ≤ n) (hr : 2 ≤ r) :
    roundCount n r ≤ 20 * Real.log n * Real.log r := by
  have hl2 := Real.log_two_gt_d9
  have ha : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hb : Real.log 2 ≤ Real.log r := Real.log_le_log (by norm_num) (by exact_mod_cast hr)
  have hk : (Nat.log 2 (n + 1) : ℝ) * Real.log 2 ≤ Real.log (n + 1) := by
    have hpow : (2 : ℝ) ^ Nat.log 2 (n + 1) ≤ n + 1 := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : n + 1 ≠ 0)
    simpa [Real.log_pow] using Real.log_le_log (by positivity) hpow
  have hceil := Nat.ceil_lt_add_one
    (mul_nonneg (Nat.cast_nonneg (Nat.log 2 (n + 1) + 3)) (Real.log_nonneg (by simp) :
      0 ≤ Real.log (r + 1)))
  have hk₀ : (0 : ℝ) ≤ Nat.log 2 (n + 1) := Nat.cast_nonneg _
  have key : Real.log 2 * (roundCount n r : ℝ) ≤ Real.log 2 * (20 * Real.log n * Real.log r) := by
    rw [roundCount, Nat.cast_add, Nat.cast_one]
    push_cast at hceil ⊢
    nlinarith [mul_le_mul_of_nonneg_left (log_succ_le_two_mul_log hr)
        (by linarith : (0 : ℝ) ≤ Nat.log 2 (n + 1) + 3),
      mul_le_mul_of_nonneg_left (hk.trans (log_succ_le_two_mul_log hn))
        (by linarith : (0 : ℝ) ≤ 2 * Real.log r),
      mul_le_mul_of_nonneg_left ha (by linarith : (0 : ℝ) ≤ Real.log r),
      mul_le_mul ha hb (by linarith) (by linarith),
      mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ Real.log n)
        (by linarith : (0 : ℝ) ≤ Real.log r)) (by linarith : (0 : ℝ) ≤ 15 * Real.log 2 - 10)]
  exact le_of_mul_le_mul_left key (by linarith)

variable [Countable α]

lemma exists_cover_core {G : Hypergraph α} (hV : V(G).Finite) {p : unitInterval}
    {q δ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (hq₀ : 0 < q) (hpq : (p : ℝ) = 32 * q) (hδ₀ : 0 < δ)
    (hδ : δ ≤ 1 / 2) {L : ℕ} (hL : 3 ≤ L) (hLV : V(G).ncard + 1 ≤ 2 ^ L) {m r : ℕ}
    (hm : (nextk L)^[m] r = 0) (hG2 : ∀ e ∈ E(G), 2 ≤ e.ncard)
    (hhc : ∀ L, G.IsIndep L → (1 - δ) ^ L.ncard * p ^ L.ncard * setBer(V(G), p).real G.indepSets ≤
      setBer(V(G), p).real {J ∈ G.indepSets | L ⊆ J}) :
    ∃ F : Hypergraph α, V(F) ⊆ V(G) ∧ (∀ e ∈ E(F), e.Nonempty) ∧
      F.Covers (G.restrict {e | e.ncard ≤ r}) ∧ F.weight q ≤ 20 * m * (q * δ * V(G).ncard) := by
  have hU : G.IsIndep ∅ := ⟨empty_subset _, fun e he he' ↦ by
    simpa [subset_empty_iff.1 he'] using hG2 e he⟩
  obtain ⟨F, hFV, hFne, hFcov, hFw⟩ := exists_cover_of_iterate hV hp₀ hp₁ hq₀ hpq hδ₀ hδ hL hLV
    hG2 hhc hm hU (Ψ := 0) (by simp) le_rfl (G' := G.restrict {e | e.ncard ≤ r})
    (fun e he ↦ ⟨e, he.1, sdiff_empty⟩) fun _ he ↦ he.2
  exact ⟨F, hFV, hFne, hFcov, by simpa using hFw⟩

lemma exists_fingerprints_containers_cover_of_mul_le {H : Hypergraph α} (hV : V(H).Finite) {r : ℕ}
    (hH : H.IsBounded r) {q δ : ℝ} (hq₀ : 0 < q) (hqδ : 640 * roundCount V(H).ncard r * q ≤ δ)
    (hδ : δ < 1 / 2) :
    ∃ (𝒮 : Set (Set α)) (g f : Set α → Set α),
      (∀ I, H.IsIndep I → g I ∈ 𝒮 ∧ g I ⊆ I ∧ I ⊆ f (g I)) ∧
      ∀ S ∈ 𝒮, S ⊆ V(H) ∧ f S ⊆ V(H) ∧
        S.ncard ≤ 32 * q * (f S).ncard +
          640 * roundCount V(H).ncard r * q * (V(H) \ f S).ncard / δ ∧
        ∃ G : Hypergraph α, V(G) = f S ∧ (∀ e ∈ E(G), e.Nonempty) ∧
          G.Covers (H.induce (f S)) ∧ G.weight q ≤ δ * q * (f S).ncard := by
  set m := roundCount V(H).ncard r
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast one_le_roundCount _ _
  have hδ₀ : 0 < δ := by nlinarith
  have hδm : δ / (20 * m) ≤ δ / 20 := div_le_div_of_nonneg_left hδ₀.le (by norm_num) (by linarith)
  have hcase : 32 * q ≤ δ / (20 * m) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  set p : unitInterval := ⟨32 * q, by positivity, by linarith⟩
  have hp₀ : 0 < p := unitInterval.coe_pos.1 (by simp [p, hq₀])
  have hp₁ : p < 1 := unitInterval.coe_lt_one.1 (by simp only [p]; linarith)
  obtain ⟨𝒮, g, f, hg, hf⟩ := HypergraphContainers.Interpolating.exists_fingerprints_containers
    hV hp₀ hcase (by linarith)
  refine ⟨𝒮, g, f, hg, ?_⟩
  intro S hS
  obtain ⟨hSV, hfSV, hcard, G, hGV, hG2, hGcov, hhc⟩ := hf S hS
  refine ⟨hSV, hfSV, ?_, ?_⟩
  · have : δ / (20 * m) * S.ncard ≤
        32 * q * ((V(H) \ f S).ncard + δ / (20 * m) * (f S).ncard) := hcard
    rw [← sub_le_iff_le_add', le_div_iff₀ hδ₀]
    field_simp at this
    linarith
  have hGf : V(G) ⊆ f S := hGV ▸ sdiff_subset
  obtain ⟨F, hFV, hFne, hFcov, hFw⟩ := exists_cover_core (hV.subset (hGf.trans hfSV)) hp₀ hp₁
    hq₀ rfl (by positivity) (by linarith) (L := Nat.log 2 (V(H).ncard + 1) + 3) (m := m)
    (by grind)
    ((Nat.add_le_add_right (ncard_le_ncard (hGf.trans hfSV) hV) 1).trans
      (Nat.lt_pow_succ_log_self (by norm_num) _).le |>.trans
        (Nat.pow_le_pow_right (by norm_num) (by grind)))
    (iterate_nextk_eq_zero (by grind) r) hG2 hhc
  refine ⟨⟨f S, E(F), fun e he ↦ (subset_vertexSet_of_mem_edgeSet he).trans (hFV.trans hGf)⟩,
    rfl, hFne, ?_, ?_⟩
  · refine hFcov.trans ?_
    rintro e ⟨he, heS⟩
    obtain ⟨e', he', he'e⟩ := hGcov e ⟨he, heS⟩
    exact ⟨e', ⟨he', (ncard_le_ncard he'e (hV.subset (subset_vertexSet_of_mem_edgeSet he))).trans
      (hH e he)⟩, he'e⟩
  · grw [weight, ← ncard_le_ncard hGf (hV.subset hfSV)]
    refine hFw.trans_eq ?_
    field_simp

lemma exists_fingerprints_containers_cover {H : Hypergraph α} (hV : V(H).Finite) {r : ℕ}
    (hH : H.IsBounded r) {q δ : ℝ} (hq₀ : 0 < q) (hqδ : q < δ) (hδ : δ < 1 / 2) :
    ∃ (𝒮 : Set (Set α)) (g f : Set α → Set α),
      (∀ I, H.IsIndep I → g I ∈ 𝒮 ∧ g I ⊆ I ∧ I ⊆ f (g I)) ∧
      ∀ S ∈ 𝒮, S ⊆ V(H) ∧ f S ⊆ V(H) ∧
        S.ncard ≤ 640 * roundCount V(H).ncard r * q * V(H).ncard / δ ∧
        ∃ G : Hypergraph α, V(G) = f S ∧ (∀ e ∈ E(G), e.Nonempty) ∧
          G.Covers (H.induce (f S)) ∧ G.weight q ≤ δ * q * (f S).ncard := by
  set m := roundCount V(H).ncard r
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast one_le_roundCount _ _
  have hδ₀ : 0 < δ := hq₀.trans hqδ
  by_cases hcase : 640 * m * q ≤ δ
  · obtain ⟨𝒮, g, f, hg, hf⟩ := exists_fingerprints_containers_cover_of_mul_le hV hH hq₀ hcase hδ
    refine ⟨𝒮, g, f, hg, ?_⟩
    intro S hS
    obtain ⟨hSV, hfSV, hcard, hG⟩ := hf S hS
    refine ⟨hSV, hfSV, ?_, hG⟩
    have hn : ((V(H) \ f S).ncard : ℝ) + (f S).ncard = V(H).ncard := by
      exact_mod_cast ncard_sdiff_add_ncard_of_subset hfSV hV
    grw [hcard]
    rw [le_div_iff₀ hδ₀, add_mul, div_mul_cancel₀ _ hδ₀.ne', ← hn]
    nlinarith [(by positivity : (0 : ℝ) ≤ q * (f S).ncard)]
  · push Not at hcase
    refine ⟨H.indepSets, id, id, fun I hI ↦ ⟨hI, subset_rfl, subset_rfl⟩, ?_⟩
    intro S hS
    refine ⟨IsIndep.subset_vertexSet hS, IsIndep.subset_vertexSet hS, ?_, ⟨S, ∅, by simp⟩, rfl,
      by simp, fun e ⟨he, heS⟩ ↦ absurd heS (IsIndep.not_subset hS he), ?_⟩
    swap
    · simpa [weight] using mul_nonneg (mul_nonneg hδ₀.le hq₀.le) (Nat.cast_nonneg S.ncard)
    rw [le_div_iff₀ hδ₀]
    grw [ncard_le_ncard (IsIndep.subset_vertexSet hS) hV]
    nlinarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ V(H).ncard)]

end HypergraphContainers.Sprinkle
end

-- HypergraphContainers.Cover
section

open MeasureTheory ProbabilityTheory Set HypergraphContainers.Sprinkle

namespace Hypergraph

variable {α : Type*} {H : Hypergraph α}

lemma mul_roundCount_le {n r : ℕ} (hn : 2 ≤ n) (hr : 2 ≤ r) {q δ : ℝ} (hq₀ : 0 ≤ q)
    (hδ₀ : 0 ≤ δ) :
    640 * roundCount n r * q * n / δ ≤ 2 ^ 14 * q * Real.log n * Real.log r * n / δ := by
  have hqn : 0 ≤ q * n := mul_nonneg hq₀ (Nat.cast_nonneg n)
  refine div_le_div_of_nonneg_right ?_ hδ₀
  nlinarith [mul_le_mul_of_nonneg_right (roundCount_le_mul_log hn hr) hqn,
    mul_nonneg (mul_nonneg (Real.log_natCast_nonneg n) (Real.log_natCast_nonneg r)) hqn]

theorem exists_containers_cover (hV : 2 ≤ V(H).ncard) {r : ℕ} (hr : 2 ≤ r) (hH : H.IsBounded r)
    {q δ : ℝ} (hq₀ : 0 < q) (hqδ : q < δ) (hδ : δ < 1 / 2) :
    ∃ F : ContainerFingerprintFamily H, ∀ S ∈ F.fingerprints,
      S.ncard ≤ 2 ^ 14 * q * Real.log V(H).ncard * Real.log r * V(H).ncard / δ ∧
      ∃ G : Hypergraph α, V(G) = F.container S ∧ (∀ e ∈ E(G), e.Nonempty) ∧
        G.Covers (H.induce (F.container S)) ∧ G.weight q ≤ δ * q * (F.container S).ncard := by
  have := (finite_of_ncard_pos (by grind : 0 < V(H).ncard)).to_subtype
  rw [exists_containerFingerprintFamily_iff (P := fun S C ↦
    S.ncard ≤ 2 ^ 14 * q * Real.log V(H).ncard * Real.log r * V(H).ncard / δ ∧
      ∃ G : Hypergraph α, V(G) = C ∧ (∀ e ∈ E(G), e.Nonempty) ∧ G.Covers (H.induce C) ∧
        G.weight q ≤ δ * q * C.ncard)]
  refine exists_fingerprints_containers_cover_of_comap (R := Set.Nonempty)
    (fun _ he ↦ he.image _) ?_
  obtain ⟨𝒮, g, f, hg, hf⟩ := exists_fingerprints_containers_cover
    (H := H.comap ((↑) : V(H) → α))
    (toFinite _) (r := r) (fun e he ↦ by
      rw [← ncard_image_of_injective _ Subtype.val_injective]
      exact hH _ he) hq₀ hqδ hδ
  refine ⟨𝒮, g, f, hg, fun S hS ↦ ?_⟩
  obtain ⟨hSV, hfV, hcard, hG⟩ := hf S hS
  rw [ncard_vertexSet_comap_val] at hcard
  exact ⟨hSV, hfV, hcard.trans (mul_roundCount_le hV hr hq₀.le (hq₀.trans hqδ).le), hG⟩

end Hypergraph
end

-- BddDegreeSizeRamseyViaContainers.Basic
section

open Real

namespace BddDegreeSizeRamseyViaContainers

def ramseyBound (t k : ℕ) : ℕ := (t + 1) ^ ((t + 1) * k)

namespace AvoidingEmbedding

noncomputable def beta (δ : ℝ) (Δ : ℕ) : ℝ := (δ / 8) ^ (Δ + 1)

noncomputable def epsilon (δ : ℝ) (Δ : ℕ) : ℝ := beta δ Δ ^ 2 / (16 * Δ)

end AvoidingEmbedding

namespace Supersaturation

noncomputable def delta (α : ℝ) : ℝ := min α 1 / 16

noncomputable def epsilon (Δ : ℕ) (α : ℝ) : ℝ := AvoidingEmbedding.epsilon (delta α) Δ

noncomputable def M (Δ : ℕ) (α : ℝ) : ℕ :=
  SzemerediRegularity.bound (epsilon Δ α) ⌈1 / epsilon Δ α⌉₊

noncomputable def C (Δ : ℕ) (α : ℝ) : ℝ := 2 * M Δ α / epsilon Δ α

noncomputable def CWeight (Δ : ℕ) (α : ℝ) : ℝ := 2 * max 1 (C Δ α)

end Supersaturation

namespace Containers

noncomputable def C (Δ : ℕ) (α : ℝ) : ℝ := 2 ^ 17 * Supersaturation.CWeight Δ α ^ 3

end Containers

namespace SizeRamsey

noncomputable def θ (Δ : ℕ) : ℝ := (Δ ^ 2 + Δ - 4) / (2 * (Δ - 1))

noncomputable def k (Δ t : ℕ) : ℕ := (Nat.exists_infinite_primes (ramseyBound t (Δ + 2) + 1)).choose

noncomputable def α (Δ t : ℕ) : ℝ := 1 / (64 * t * k Δ t ^ 2)

noncomputable def C' (Δ t : ℕ) : ℝ :=
  64 * k Δ t ^ 2 * (t * Containers.C Δ (α Δ t) + 2)

noncomputable def K (Δ t : ℕ) : ℕ :=
  ⌈Containers.C Δ (α Δ t)⌉₊ + ⌈((6 * θ Δ) ^ 3 * C' Δ t) ^ (2 * θ Δ)⌉₊ +
    2 * t + 3

end SizeRamsey

open SizeRamsey in

noncomputable def C₁ (Δ t : ℕ) : ℝ :=
  3 * k Δ t ^ 2 * C' Δ t * (k Δ t ^ 2 * K Δ t + 1) ^ 2 *
    (2 * log (k Δ t ^ 2 * K Δ t + 1) + 1) ^ 3

end BddDegreeSizeRamseyViaContainers
end

-- BddDegreeSizeRamseyViaContainers.Analysis.Log
section

open Finset Real

namespace BddDegreeSizeRamseyViaContainers

lemma log_pow_three_le_mul_rpow {γ ε x : ℝ} (hγ : 0 < γ) (hε : 0 < ε)
    (hx : ((6 / γ) ^ 3 / ε) ^ (2 / γ) ≤ x) : log x ^ 3 ≤ ε * x ^ γ := by
  have hK : 0 < (6 / γ) ^ 3 / ε := by positivity
  have hx₀ : 0 < x := (rpow_pos_of_pos hK _).trans_le hx
  have hKx : (6 / γ) ^ 3 ≤ ε * x ^ (γ / 2) := by
    rw [← div_le_iff₀' hε]
    calc (6 / γ) ^ 3 / ε = (((6 / γ) ^ 3 / ε) ^ (2 / γ)) ^ (γ / 2) := by
          rw [← rpow_mul hK.le, div_mul_div_comm, mul_comm, div_self (by positivity), rpow_one]
      _ ≤ x ^ (γ / 2) := by gcongr
  rcases le_total (log x) 0 with h | h
  · exact ((Odd.pow_nonpos_iff (by grind)).2 h).trans (by positivity)
  calc log x ^ 3 ≤ (x ^ (γ / 6) / (γ / 6)) ^ 3 := by
        grw [log_le_rpow_div hx₀.le (by positivity : 0 < γ / 6)]
    _ = (6 / γ) ^ 3 * x ^ (γ / 2) := by
        rw [div_pow, ← rpow_natCast (x ^ _), ← rpow_mul hx₀.le]
        ring_nf
    _ ≤ ε * x ^ (γ / 2) * x ^ (γ / 2) := by gcongr
    _ = ε * x ^ γ := by rw [mul_assoc, ← rpow_add hx₀]; ring_nf

end BddDegreeSizeRamseyViaContainers
end

-- BddDegreeSizeRamseyViaContainers.SimpleGraph.Count
section

namespace SimpleGraph

variable {V : Type*} [Fintype V]

lemma ncard_setOf_ncard_edgeSet_le_le (m : ℕ) :
    {G : SimpleGraph V | G.edgeSet.ncard ≤ m}.ncard ≤ (Fintype.card V ^ 2 + 1) ^ m := by
  classical
  have hsub : {G : SimpleGraph V | G.edgeSet.ncard ≤ m} ⊆
      Set.range fun g : Fin m → Option (Sym2 V) ↦ fromEdgeSet {e | some e ∈ Set.range g} := by
    intro G (hG : G.edgeSet.ncard ≤ m)
    rw [← coe_edgeFinset, Set.ncard_coe_finset] at hG
    refine ⟨fun i ↦ G.edgeFinset.toList[(i : ℕ)]?, ?_⟩
    have : {e | some e ∈ Set.range fun i : Fin m ↦ G.edgeFinset.toList[(i : ℕ)]?} =
        G.edgeSet := by
      ext e
      rw [← mem_edgeFinset, ← Finset.mem_toList, List.mem_iff_getElem?]
      constructor
      · rintro ⟨i, h⟩
        exact ⟨i, h⟩
      · rintro ⟨n, hn⟩
        exact ⟨⟨n, by grind [List.getElem?_eq_some_iff, Finset.length_toList]⟩, hn⟩
    dsimp only
    rw [this, fromEdgeSet_edgeSet]
  grw [Set.ncard_le_ncard hsub, ← Set.image_univ, Set.ncard_image_le, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_option, Fintype.card_fin,
    Fintype.card_le_of_surjective _ Sym2.mk_surjective, Fintype.card_prod, sq]

end SimpleGraph
end

/- Pass to a reduced graph of dense regular pairs. The edge loss estimate
   ensures that if the original graph is far from being F-free, then F
   maps into the reduced graph. -/

-- BddDegreeSizeRamseyViaContainers.SimpleGraph.Regularity
section

open Finset Fintype

namespace SimpleGraph

section
variable {α : Type*} [DecidableEq α] {A : Finset α} {P : Finpartition A} {G : SimpleGraph α}
  [DecidableRel G.Adj] {ε δ η : ℝ}

def reducedGraph (G : SimpleGraph α) [DecidableRel G.Adj] (P : Finpartition A) (ε δ : ℝ) :
    SimpleGraph P.parts where
  Adj U W := U ≠ W ∧ G.IsUniform ε U W ∧ δ ≤ G.edgeDensity U W
  symm := ⟨fun _ _ ⟨h, hu, hd⟩ ↦ ⟨h.symm, hu.symm, by rwa [edgeDensity_comm]⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩

end

section
variable {α : Type*} [DecidableEq α] {A : Finset α} {P : Finpartition A} {G : SimpleGraph α}
  [DecidableRel G.Adj] {ε δ η : ℝ}

lemma filter_adj_and_not_adj_regularityReduced_subset :
    (A ×ˢ A).filter (fun (x, y) ↦ G.Adj x y ∧ ¬(G.regularityReduced P ε δ).Adj x y) ⊆
      (P.nonUniforms G ε).biUnion (fun (U, V) ↦ U ×ˢ V) ∪ P.parts.biUnion offDiag ∪
        (P.sparsePairs G δ).biUnion fun (U, V) ↦ G.interedges U V := by
  rintro ⟨x, y⟩
  simp only [mem_filter, regularityReduced_adj, not_and, not_exists, not_le, mem_biUnion,
    mem_union, mem_product, Prod.exists, mem_offDiag, and_imp, or_assoc, and_assoc,
    P.mk_mem_nonUniforms, Finpartition.mk_mem_sparsePairs, mem_interedges_iff]
  intro hx hy h h'
  replace h' := h' h
  obtain ⟨U, hU, hx⟩ := P.exists_mem hx
  obtain ⟨V, hV, hy⟩ := P.exists_mem hy
  obtain rfl | hUV := eq_or_ne U V
  · exact Or.inr (Or.inl ⟨U, hU, hx, hy, G.ne_of_adj h⟩)
  by_cases h₂ : G.IsUniform ε U V
  · exact Or.inr <| Or.inr ⟨U, V, hU, hV, hUV, h' _ hU _ hV hx hy hUV h₂, hx, hy, h⟩
  · exact Or.inl ⟨U, V, hU, hV, hUV, h₂, hx, hy⟩

end

section
variable {α : Type*} {G : SimpleGraph α}
  [DecidableRel G.Adj] {ε δ η : ℝ}

lemma card_interedges_eq_sum (s t : Finset α) :
    #(G.interedges s t) = ∑ x ∈ s, #{v ∈ t | G.Adj x v} := by
  simp only [interedges_def, card_filter, sum_product]

end

section
variable {α : Type*} [DecidableEq α] {A : Finset α} {P : Finpartition A} {G : SimpleGraph α}
  {ε δ η : ℝ}

variable [Fintype α] {P : Finpartition (univ : Finset α)}

def regularityReducedHom (G : SimpleGraph α) [DecidableRel G.Adj]
    (P : Finpartition (univ : Finset α)) (ε δ : ℝ) :
    G.regularityReduced P ε δ →g G.reducedGraph P ε δ where
  toFun x := ⟨P.part x, P.part_mem.2 (mem_univ x)⟩
  map_rel' {x y} h := by
    obtain ⟨-, S, hS, T, hT, hxS, hyT, hST, huni, hden⟩ := h
    simpa [P.part_eq_of_mem hS hxS, P.part_eq_of_mem hT hyT] using ⟨fun e ↦ hST (congrArg Subtype.val e), huni, hden⟩

end

section
variable {α : Type*} [DecidableEq α] {A : Finset α} {P : Finpartition A} {G : SimpleGraph α}
  [DecidableRel G.Adj] {ε δ η : ℝ}
variable [Fintype α] {P : Finpartition (univ : Finset α)}

lemma card_edgeFinset_sub_card_edgeFinset_regularityReduced_lt [Nonempty α] (hε : 0 < ε)
    (hδ : 0 ≤ δ) (hη : 0 < η) (hP : P.IsEquipartition) (hPε : P.IsUniform G ε)
    (hPη : 4 / η ≤ #P.parts) :
    2 * (#G.edgeFinset - #(G.regularityReduced P ε δ).edgeFinset : ℝ) <
      (4 * ε + η / 2 + 4 * δ) * card α ^ 2 := by
  let A := (P.nonUniforms G ε).biUnion fun (U, V) ↦ U ×ˢ V
  let B := P.parts.biUnion offDiag
  let C := (P.sparsePairs G δ).biUnion fun (U, V) ↦ G.interedges U V
  calc
    _ = (#((univ ×ˢ univ).filter fun (x, y) ↦
          G.Adj x y ∧ ¬(G.regularityReduced P ε δ).Adj x y) : ℝ) := by
      rw [univ_product_univ, mul_sub, filter_and_not, cast_card_sdiff]
      · norm_cast
        rw [two_mul_card_edgeFinset, two_mul_card_edgeFinset]
      · gcongr with xy _
        intro hxy
        exact regularityReduced_le hxy
    _ ≤ #(A ∪ B ∪ C) := by grw [filter_adj_and_not_adj_regularityReduced_subset]
    _ ≤ #A + #B + #C := by norm_cast; grw [card_union_le, card_union_le]
    _ < 4 * ε * card α ^ 2 + η / 2 * card α ^ 2 + 4 * δ * card α ^ 2 := by
      rw [← card_univ]
      linarith [hP.sum_nonUniforms_lt univ_nonempty hε hPε, hP.card_biUnion_offDiag_le hη hPη,
        hP.card_interedges_sparsePairs_le (G := G) hδ]
    _ = _ := by ring

end

section
variable {α : Type*} {G : SimpleGraph α}
  [DecidableRel G.Adj] {ε δ η : ℝ}

lemma nonempty_and_nonempty_of_edgeDensity_pos {s t : Finset α}
    (h : (0 : ℝ) < G.edgeDensity s t) : s.Nonempty ∧ t.Nonempty := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp at h
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp at h
  exact ⟨hs, ht⟩

lemma edgeDensity_lt_of_forall_card_filter_adj_lt {D B : Finset α} (hD : D.Nonempty)
    (hB : B.Nonempty) (h : ∀ x ∈ D, #{v ∈ B | G.Adj x v} < δ * #B) : G.edgeDensity D B < δ := by
  rw [edgeDensity_def]
  push_cast
  rw [div_lt_iff₀ (by positivity), card_interedges_eq_sum, Nat.cast_sum]
  grw [sum_lt_sum_of_nonempty hD h, sum_const, nsmul_eq_mul]
  linarith

lemma card_filter_card_filter_adj_lt_lt {s t B : Finset α} (hst : G.IsUniform ε s t)
    (hd : 2 * δ ≤ G.edgeDensity s t) (hδ : 0 < δ) (hεδ : ε ≤ δ) (hB : B ⊆ t)
    (hBt : #t * ε ≤ #B) : #{x ∈ s | #{v ∈ B | G.Adj x v} < δ * #B} < #s * ε := by
  by_contra! h
  have hε := hst.pos
  obtain ⟨hs, ht⟩ := nonempty_and_nonempty_of_edgeDensity_pos (G := G) (by linarith)
  have hD : (0 : ℝ) < #{x ∈ s | #{v ∈ B | G.Adj x v} < δ * #B} := by grw [← h]; positivity
  have hB₀ : (0 : ℝ) < #B := by grw [← hBt]; positivity
  obtain ⟨hlow, -⟩ := abs_lt.1 (hst (filter_subset _ s) hB h hBt)
  linarith [edgeDensity_lt_of_forall_card_filter_adj_lt (G := G) (δ := δ)
    (card_pos.1 (mod_cast hD)) (card_pos.1 (mod_cast hB₀)) (by simp +contextual)]

end

end SimpleGraph
end

-- BddDegreeSizeRamseyViaContainers.SimpleGraph.HomCount
section

open Finset Function

namespace SimpleGraph

variable {α β : Type*} [Fintype α] [Finite β] {G : SimpleGraph β} {H : SimpleGraph α}
  [DecidableRel H.Adj] {Δ k : ℕ} {S : β → Finset α}

lemma two_mul_card_connectedComponent_le_card (hG : ∀ a, ∃ b, G.Adj a b) :
    2 * Nat.card G.ConnectedComponent ≤ Nat.card β := by
  choose nbr hnbr using hG
  set f : G.ConnectedComponent × Bool → β := fun (C, i) ↦ bif i then nbr C.out else C.out
  have hf (C : G.ConnectedComponent) (i : Bool) : G.connectedComponentMk (f (C, i)) = C := by
    cases i
    · exact C.out_eq
    · exact (ConnectedComponent.connectedComponentMk_eq_of_adj (hnbr C.out)).symm.trans C.out_eq
  have hinj : Injective f := by
    rintro ⟨C, i⟩ ⟨C', i'⟩ h
    obtain rfl : C = C' := by rw [← hf C i, h, hf]
    cases i <;> cases i' <;> grind [G.ne_of_adj (hnbr C.out)]
  grw [← Nat.card_le_card_of_injective f hinj, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool),
    Fintype.card_bool, mul_comm]

lemma ncard_setOf_isHom_eqOn_le (hH : ∀ x, H.degree x ≤ Δ) (R : Finset β)
    (hR : ∀ b, ∃ r ∈ R, G.Reachable r b) (σ : β → α) :
    {ζ : β → α | (∀ ⦃a b⦄, G.Adj a b → H.Adj (ζ a) (ζ b)) ∧ Set.EqOn ζ σ R}.ncard ≤
      Δ ^ (Nat.card β - #R) := by
  classical
  obtain ⟨_⟩ := nonempty_fintype β
  generalize hk : Nat.card β - #R = k
  induction k generalizing R σ with
  | zero =>
    obtain rfl : R = univ := eq_univ_of_card R (by grind [card_le_univ R, Nat.card_eq_fintype_card])
    refine (Set.ncard_le_one_iff (Set.toFinite _)).2 ?_
    rintro ζ ζ' ⟨-, hζ⟩ ⟨-, hζ'⟩
    ext b
    rw [hζ (mem_univ b), hζ' (mem_univ b)]
  | succ k ih =>
    obtain ⟨x, hx⟩ : ∃ x, x ∉ R := by
      by_contra! h
      grind [eq_univ_of_forall h, card_univ, Nat.card_eq_fintype_card]
    obtain ⟨r, hr, ⟨p⟩⟩ := hR x
    obtain ⟨d, -, hdR, hdx⟩ := p.exists_boundary_dart R hr hx
    grw [Set.ncard_le_ncard (t := ⋃ w ∈ H.neighborFinset (σ d.fst), {ζ : β → α |
      (∀ ⦃a b⦄, G.Adj a b → H.Adj (ζ a) (ζ b)) ∧ Set.EqOn ζ (update σ d.snd w) ↑(insert d.snd R)})
      ?_ (Set.toFinite _), set_ncard_biUnion_le]
    · grw [sum_le_card_nsmul _ _ (Δ ^ k), card_neighborFinset_eq_degree, smul_eq_mul, hH,
        pow_succ']
      intro w _
      refine ih (insert d.snd R) ?_ (update σ d.snd w) (by grind [card_insert_of_notMem hdx])
      intro b
      obtain ⟨r, hr, h⟩ := hR b
      exact ⟨r, mem_insert_of_mem hr, h⟩
    rintro ζ ⟨hζ, hζR⟩
    refine Set.mem_biUnion (x := ζ d.snd) ?_ ⟨hζ, ?_⟩
    · rw [mem_coe, mem_neighborFinset, ← hζR (mem_coe.2 hdR)]
      exact hζ d.adj
    intro b hb
    grind [update_apply, Set.EqOn, coe_insert]

lemma ncard_setOf_isHom_forall_mem_apply_eq_le (hH : ∀ x, H.degree x ≤ Δ)
    (hS : ∀ b, #(S b) ≤ k) (r : β) (u : α) :
    {ζ : β → α | (∀ ⦃a b⦄, G.Adj a b → H.Adj (ζ a) (ζ b)) ∧ (∀ b, ζ b ∈ S b) ∧ ζ r = u}.ncard ≤
      k ^ (Nat.card G.ConnectedComponent - 1) *
        Δ ^ (Nat.card β - Nat.card G.ConnectedComponent) := by
  classical
  obtain ⟨_⟩ := nonempty_fintype β
  obtain ⟨_⟩ := nonempty_fintype G.ConnectedComponent
  choose rep hrep using fun c : G.ConnectedComponent ↦ c.exists_rep
  set rep' : G.ConnectedComponent → β := fun c ↦ if c = G.connectedComponentMk r then r else rep c
  have hrep' (c) : G.connectedComponentMk (rep' c) = c := by grind [connectedComponentMk]
  set R := univ.image rep'
  have hR : #R = Nat.card G.ConnectedComponent := by
    rw [card_image_of_injective _ (LeftInverse.injective hrep'), card_univ,
      Nat.card_eq_fintype_card]
  set ext : (↥(R.erase r) → α) → β → α := fun τ b ↦
    if hb : b ∈ R.erase r then τ ⟨b, hb⟩ else u
  grw [Set.ncard_le_ncard (t := ⋃ τ ∈ Fintype.piFinset fun b : ↥(R.erase r) ↦ S b,
    {ζ : β → α | (∀ ⦃a b⦄, G.Adj a b → H.Adj (ζ a) (ζ b)) ∧ Set.EqOn ζ (ext τ) R}) ?_
    (Set.toFinite _), set_ncard_biUnion_le]
  · grw [sum_le_card_nsmul _ _ (Δ ^ (Nat.card β - #R)), Fintype.card_piFinset, smul_eq_mul,
      prod_le_pow_card univ (fun b : ↥(R.erase r) ↦ #(S b)) k (by simp [hS])]
    · rw [card_univ, Fintype.card_coe,
        card_erase_of_mem (mem_image.2 ⟨G.connectedComponentMk r, mem_univ _, by simp [rep']⟩),
        hR]
    intro τ _
    refine ncard_setOf_isHom_eqOn_le hH R ?_ (ext τ)
    intro b
    exact ⟨rep' (G.connectedComponentMk b), mem_image_of_mem _ (mem_univ _),
      ConnectedComponent.exact (hrep' _)⟩
  rintro ζ ⟨hζ, hS, rfl⟩
  refine Set.mem_biUnion (x := fun b : ↥(R.erase r) ↦ ζ b) (by simp [hS]) ⟨hζ, ?_⟩
  intro b hb
  grind

lemma ncard_setOf_isHom_forall_mem_exists_apply_eq_le (hH : ∀ x, H.degree x ≤ Δ)
    (hS : ∀ b, #(S b) ≤ k) (u : α) :
    {ζ : β → α | (∀ ⦃a b⦄, G.Adj a b → H.Adj (ζ a) (ζ b)) ∧ (∀ b, ζ b ∈ S b) ∧ ∃ r, ζ r = u}.ncard ≤
      Nat.card β * (k ^ (Nat.card G.ConnectedComponent - 1) *
        Δ ^ (Nat.card β - Nat.card G.ConnectedComponent)) := by
  obtain ⟨_⟩ := nonempty_fintype β
  grw [Set.ncard_le_ncard (t := ⋃ r, {ζ : β → α | (∀ ⦃a b⦄, G.Adj a b → H.Adj (ζ a) (ζ b)) ∧
    (∀ b, ζ b ∈ S b) ∧ ζ r = u}) ?_ (Set.toFinite _), Set.ncard_iUnion_le_of_fintype,
    sum_le_card_nsmul _ _ _ fun r _ ↦ ncard_setOf_isHom_forall_mem_apply_eq_le hH hS r u,
    card_univ, smul_eq_mul, Fintype.card_eq_nat_card]
  rintro ζ ⟨hζ, hS, r, hr⟩
  exact Set.mem_iUnion.2 ⟨r, hζ, hS, hr⟩

end SimpleGraph
end

/- Count embeddings into the prescribed parts which avoid a family of
   forbidden subgraphs. The induction compares the number of such maps
   on U with the number on U with one vertex removed. -/

-- BddDegreeSizeRamseyViaContainers.Supersaturation.AvoidingEmbedding
section

open Finset Function

namespace BddDegreeSizeRamseyViaContainers.AvoidingEmbedding

variable {δ : ℝ} {Δ : ℕ}

lemma beta_pos (hδ : 0 < δ) : 0 < beta δ Δ := by
  unfold beta
  positivity

lemma beta_le_div_eight (hδ : 0 < δ) (hδ₁ : δ ≤ 1) : beta δ Δ ≤ δ / 8 :=
  pow_le_of_le_one (by positivity) (by linarith) (by grind)

lemma beta_le_one (hδ : 0 < δ) (hδ₁ : δ ≤ 1) : beta δ Δ ≤ 1 := by
  linarith [beta_le_div_eight (Δ := Δ) hδ hδ₁]

lemma epsilon_pos (hΔ : 1 ≤ Δ) (hδ : 0 < δ) : 0 < epsilon δ Δ :=
  div_pos (pow_pos (beta_pos hδ) 2) (mul_pos (by norm_num) (Nat.cast_pos.2 hΔ))

lemma sixteen_mul_epsilon_mul (hΔ : 1 ≤ Δ) (δ : ℝ) :
    16 * epsilon δ Δ * Δ = beta δ Δ ^ 2 := by
  have : (Δ : ℝ) ≠ 0 := by positivity
  unfold epsilon
  field_simp

lemma sixteen_mul_epsilon_le (hΔ : 1 ≤ Δ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    16 * epsilon δ Δ ≤ beta δ Δ := by
  nlinarith [sixteen_mul_epsilon_mul hΔ δ, epsilon_pos hΔ hδ, beta_pos (Δ := Δ) hδ,
    beta_le_one (Δ := Δ) hδ hδ₁, (Nat.one_le_cast.2 hΔ : (1 : ℝ) ≤ Δ)]

lemma four_mul_mul_epsilon_le (hΔ : 1 ≤ Δ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    4 * Δ * epsilon δ Δ ≤ beta δ Δ := by
  nlinarith [sixteen_mul_epsilon_mul hΔ δ, beta_pos (Δ := Δ) hδ, beta_le_one (Δ := Δ) hδ hδ₁]

lemma epsilon_le_div_two (hΔ : 1 ≤ Δ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) : epsilon δ Δ ≤ δ / 2 := by
  linarith [sixteen_mul_epsilon_le hΔ hδ hδ₁, beta_le_div_eight (Δ := Δ) hδ hδ₁]

lemma four_mul_beta_le (hδ : 0 < δ) : 4 * beta δ Δ ≤ (δ / 2) ^ Δ * δ := by
  rw [beta, pow_succ]
  nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ δ / 8) (by linarith : δ / 8 ≤ δ / 2) Δ,
    (by positivity : 0 ≤ (δ / 2) ^ Δ)]

lemma two_mul_epsilon_le (hΔ : 1 ≤ Δ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    2 * epsilon δ Δ ≤ (δ / 2) ^ Δ * δ := by
  linarith [four_mul_beta_le (Δ := Δ) hδ, sixteen_mul_epsilon_le hΔ hδ hδ₁,
    beta_pos (Δ := Δ) hδ, epsilon_pos hΔ hδ]

end BddDegreeSizeRamseyViaContainers.AvoidingEmbedding

namespace SimpleGraph

open BddDegreeSizeRamseyViaContainers.AvoidingEmbedding

section
variable {V α W : Type*} [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]
  {X : SimpleGraph V} {H : SimpleGraph α} {A : W → Finset V} {ψ : α → W}
  {𝓕 : Set (SimpleGraph V)} {φ₀ : α → V}

def IsPartialEmbedding (X : SimpleGraph V) (H : SimpleGraph α) (A : W → Finset V)
    (ψ : α → W) (φ₀ : α → V) (U : Finset α) (φ : α → V) : Prop :=
  Set.InjOn φ U ∧ (∀ x ∈ U, ∀ y ∈ U, H.Adj x y → X.Adj (φ x) (φ y)) ∧
    (∀ x ∈ U, φ x ∈ A (ψ x)) ∧ ∀ x ∉ U, φ x = φ₀ x

def Covers (H : SimpleGraph α) (U : Finset α) (φ : α → V) (F : SimpleGraph V) : Prop :=
  ∀ ⦃a b⦄, F.Adj a b → ∃ x ∈ U, ∃ y ∈ U, H.Adj x y ∧ φ x = a ∧ φ y = b

open scoped Classical in

noncomputable def avoiding (X : SimpleGraph V) (H : SimpleGraph α) (A : W → Finset V)
    (ψ : α → W) (𝓕 : Set (SimpleGraph V)) (φ₀ : α → V) (U : Finset α) : Finset (α → V) :=
  {φ | IsPartialEmbedding X H A ψ φ₀ U φ ∧ ∀ F ∈ 𝓕, ¬ Covers H U φ F}

lemma mem_avoiding {U : Finset α} {φ : α → V} :
    φ ∈ avoiding X H A ψ 𝓕 φ₀ U ↔
      IsPartialEmbedding X H A ψ φ₀ U φ ∧ ∀ F ∈ 𝓕, ¬ Covers H U φ F := by
  simp [avoiding]

end

section
variable {V α W : Type*}
  {X : SimpleGraph V} {H : SimpleGraph α} {A : W → Finset V} {ψ : α → W}
  {𝓕 : Set (SimpleGraph V)} {φ₀ : α → V}

lemma IsPartialEmbedding.apply_eq_of_notMem {U : Finset α} {φ : α → V}
    (hφ : IsPartialEmbedding X H A ψ φ₀ U φ) {x : α} (hx : x ∉ U) : φ x = φ₀ x := by
  obtain ⟨-, -, -, h⟩ := hφ
  exact h x hx

lemma IsPartialEmbedding.apply_mem {U : Finset α} {φ : α → V}
    (hφ : IsPartialEmbedding X H A ψ φ₀ U φ) {x : α} (hx : x ∈ U) : φ x ∈ A (ψ x) := by
  obtain ⟨-, -, h, -⟩ := hφ
  exact h x hx

end

section
variable {V α W : Type*} [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]
  {X : SimpleGraph V} {H : SimpleGraph α} {A : W → Finset V} {ψ : α → W}
  {𝓕 : Set (SimpleGraph V)} {φ₀ : α → V}

lemma piecewise_mem_avoiding {S U : Finset α} {φ φ' : α → V} (hSU : S ⊆ U)
    (hφ' : φ' ∈ avoiding X H A ψ 𝓕 φ₀ U) (hφφ' : Set.EqOn φ φ' S) :
    S.piecewise φ φ₀ ∈ avoiding X H A ψ 𝓕 φ₀ S := by
  obtain ⟨⟨hinj, hadj, hA, -⟩, hF⟩ := mem_avoiding.1 hφ'
  have h (x) (hx : x ∈ S) : S.piecewise φ φ₀ x = φ' x := by
    rw [piecewise_eq_of_mem _ _ _ hx, hφφ' hx]
  refine mem_avoiding.2 ⟨⟨?_, ?_, ?_, fun x hx ↦ piecewise_eq_of_notMem _ _ _ hx⟩, ?_⟩
  · intro x hx y hy hxy
    rw [h x hx, h y hy] at hxy
    exact hinj (hSU hx) (hSU hy) hxy
  · intro x hx y hy hxy
    rw [h x hx, h y hy]
    exact hadj x (hSU hx) y (hSU hy) hxy
  · intro x hx
    rw [h x hx]
    exact hA x (hSU hx)
  · intro F hF' hcov
    refine hF F hF' ?_
    intro a b hab
    obtain ⟨x, hx, y, hy, hxy, rfl, rfl⟩ := hcov hab
    exact ⟨x, hSU hx, y, hSU hy, hxy, (h x hx).symm, (h y hy).symm⟩

lemma mem_avoiding_empty (hbot : ⊥ ∉ 𝓕) : φ₀ ∈ avoiding X H A ψ 𝓕 φ₀ ∅ := by
  refine mem_avoiding.2 ⟨⟨by simp, by simp, by simp, fun _ _ ↦ rfl⟩, ?_⟩
  intro F hF hcov
  obtain rfl : F = ⊥ := by
    ext a b
    simpa [Covers] using @hcov a b
  exact hbot hF

lemma card_filter_apply_mem_le {U : Finset α} {y : α} (D : (α → V) → Finset V) :
    #{φ ∈ avoiding X H A ψ 𝓕 φ₀ U | φ y ∈ D ((U.erase y).piecewise φ φ₀)} ≤
      ∑ φ' ∈ avoiding X H A ψ 𝓕 φ₀ (U.erase y), #(D φ') := by
  rw [← card_sigma]
  refine card_le_card_of_injOn (fun φ ↦ ⟨(U.erase y).piecewise φ φ₀, φ y⟩) ?_ ?_
  · intro φ hφ
    obtain ⟨hφ, hy⟩ := mem_filter.1 hφ
    exact mem_sigma.2 ⟨piecewise_mem_avoiding (erase_subset _ _) hφ (Set.eqOn_refl _ _), hy⟩
  · intro φ hφ φ' hφ' h
    simp only [coe_filter, Set.mem_ofPred_eq, mem_avoiding] at hφ hφ'
    obtain ⟨⟨hφ, -⟩, -⟩ := hφ
    obtain ⟨⟨hφ', -⟩, -⟩ := hφ'
    obtain ⟨h₁, h₂⟩ := Sigma.mk.inj_iff.1 h
    ext x
    by_cases hx : x ∈ U.erase y
    · simpa [piecewise_eq_of_mem _ _ _ hx] using congrFun h₁ x
    by_cases hxy : x = y
    · exact hxy ▸ eq_of_heq h₂
    · rw [hφ.apply_eq_of_notMem (by grind), hφ'.apply_eq_of_notMem (by grind)]

lemma pow_mul_card_avoiding_sdiff_le {b : ℝ} (hb : 0 ≤ b) {U S : Finset α}
    (hP : ∀ U' ⊆ U, ∀ u ∈ U',
      b * #(avoiding X H A ψ 𝓕 φ₀ (U'.erase u)) ≤ #(avoiding X H A ψ 𝓕 φ₀ U')) (hS : S ⊆ U) :
    b ^ #S * #(avoiding X H A ψ 𝓕 φ₀ (U \ S)) ≤ #(avoiding X H A ψ 𝓕 φ₀ U) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert w S hw ih =>
    obtain ⟨hwU, hSU⟩ := insert_subset_iff.1 hS
    rw [card_insert_of_notMem hw, pow_succ, sdiff_insert, mul_assoc]
    grw [hP (U \ S) sdiff_subset w (mem_sdiff.2 ⟨hwU, hw⟩), ih hSU]

abbrev nbrs (H : SimpleGraph α) [DecidableRel H.Adj] (U : Finset α) (u : α) : Finset α :=
  (U.erase u).filter (H.Adj u)

lemma card_nbrs_le [DecidableRel H.Adj] {Δ : ℕ} (hH : ∀ x, H.degree x ≤ Δ) (U : Finset α)
    (u : α) : #(nbrs H U u) ≤ Δ := by
  grw [← hH u, ← card_neighborFinset_eq_degree]
  refine card_le_card ?_
  intro y hy
  grind [mem_neighborFinset]

def candidates (X : SimpleGraph V) [DecidableRel X.Adj] (H : SimpleGraph α)
    [DecidableRel H.Adj] (A : W → Finset V) (ψ : α → W) (U : Finset α) (u : α) (φ : α → V)
    (T : Finset α) : Finset V :=
  {v ∈ A (ψ u) \ ((U.erase u) \ nbrs H U u).image φ | ∀ y ∈ T, X.Adj (φ y) v}

end

section
variable {V α W : Type*} [DecidableEq V] [Fintype α] [DecidableEq α]
  {X : SimpleGraph V} {H : SimpleGraph α} {A : W → Finset V} {ψ : α → W}
  {𝓕 : Set (SimpleGraph V)} {φ₀ : α → V}

lemma candidates_insert [DecidableRel X.Adj] [DecidableRel H.Adj] (U : Finset α) (u : α)
    (φ : α → V) (y : α) (T : Finset α) :
    candidates X H A ψ U u φ (insert y T) = {v ∈ candidates X H A ψ U u φ T | X.Adj (φ y) v} := by
  ext v
  simp only [candidates, mem_filter, mem_insert, forall_eq_or_imp]
  grind

lemma candidates_subset [DecidableRel X.Adj] [DecidableRel H.Adj] (U : Finset α) (u : α)
    (φ : α → V) (T : Finset α) : candidates X H A ψ U u φ T ⊆ A (ψ u) :=
  (filter_subset _ _).trans sdiff_subset

lemma candidates_piecewise [DecidableRel X.Adj] [DecidableRel H.Adj] {U S T : Finset α}
    {u : α} (hS : (U.erase u \ nbrs H U u) ∪ T ⊆ S) (φ φ' : α → V) :
    candidates X H A ψ U u (S.piecewise φ φ') T = candidates X H A ψ U u φ T := by
  unfold candidates
  rw [image_congr (g := φ) fun x hx ↦ piecewise_eq_of_mem _ _ _ (hS (mem_union_left _ hx))]
  congr! 3 with v _ y hy
  rw [piecewise_eq_of_mem _ _ _ (hS (mem_union_right _ hy))]

lemma candidates_piecewise_erase [DecidableRel X.Adj] [DecidableRel H.Adj] {U T : Finset α}
    {u y : α} (hy : y ∈ nbrs H U u) (hyT : y ∉ T) (hT : T ⊆ nbrs H U u) (φ φ' : α → V) :
    candidates X H A ψ U u (((U.erase u).erase y).piecewise φ φ') T =
      candidates X H A ψ U u φ T := by
  refine candidates_piecewise ?_ φ φ'
  intro x hx
  grind

lemma le_card_candidates_empty [DecidableRel X.Adj] [DecidableRel H.Adj] [DecidableEq W]
    {U : Finset α} {u : α} {φ : α → V} {δ s : ℝ} (hψ : ∀ i, #{x | ψ x = i} ≤ (1 - δ) * s)
    (hsA : ∀ i, s ≤ #(A i)) (hdisj : Pairwise (Disjoint on A))
    (hφ : ∀ x ∈ U.erase u, φ x ∈ A (ψ x)) : δ * s ≤ #(candidates X H A ψ U u φ ∅) := by
  have hsub : A (ψ u) ∩ ((U.erase u) \ nbrs H U u).image φ ⊆
      ({x | ψ x = ψ u} : Finset α).image φ := by
    intro v hv
    obtain ⟨hvA, hv⟩ := mem_inter.1 hv
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hv
    obtain ⟨hx, -⟩ := mem_sdiff.1 hx
    refine mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, ?_⟩)
    by_contra h
    exact Finset.disjoint_left.1 (hdisj h) (hφ x hx) hvA
  have h := card_sdiff_add_card_inter (A (ψ u)) (((U.erase u) \ nbrs H U u).image φ)
  have h' := (card_le_card hsub).trans card_image_le
  rify at h h'
  rw [candidates, filter_true_of_mem (by simp)]
  linarith [hsA (ψ u), hψ (ψ u)]

end

section
variable {V α W : Type*}
  {X : SimpleGraph V} {H : SimpleGraph α} {A : W → Finset V} {ψ : α → W}
  {𝓕 : Set (SimpleGraph V)} {φ₀ : α → V}

noncomputable def lowDegree (X : SimpleGraph V) [DecidableRel X.Adj] (A : W → Finset V)
    (ψ : α → W) (u y : α) (ε δ : ℝ) (B : Finset V) : Finset V :=
  if #(A (ψ u)) * ε ≤ #B then {x ∈ A (ψ y) | #{v ∈ B | X.Adj x v} < δ / 2 * #B} else ∅

lemma card_lowDegree_le [DecidableRel X.Adj] {u y : α} {s ε δ : ℝ} {B : Finset V}
    (hAs : ∀ i, #(A i) ≤ 2 * s) (huni : X.IsUniform ε (A (ψ y)) (A (ψ u)))
    (hden : δ ≤ X.edgeDensity (A (ψ y)) (A (ψ u))) (hδ : 0 < δ) (hεδ : ε ≤ δ / 2) (hs : 0 ≤ s)
    (hB : B ⊆ A (ψ u)) : #(lowDegree X A ψ u y ε δ B) ≤ 2 * ε * s := by
  have hε₀ := huni.pos
  obtain h | h := le_or_gt (#(A (ψ u)) * ε) #B
  · rw [lowDegree, if_pos h]
    nlinarith [hAs (ψ y),
      card_filter_card_filter_adj_lt_lt huni (by linarith) (by positivity) hεδ hB h]
  · simpa [lowDegree, h.not_ge] using by positivity

end

section
variable {V α W : Type*} [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]
  {X : SimpleGraph V} {H : SimpleGraph α} {A : W → Finset V} {ψ : α → W}
  {𝓕 : Set (SimpleGraph V)} {φ₀ : α → V}

lemma mul_mul_le_div_mul_of_mul_le {a b s ε β : ℝ} (hβ : 0 < β) (hε : 0 ≤ ε)
    (h : β * s * a ≤ b) : a * (2 * ε * s) ≤ 2 * ε / β * b := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hβ]
  nlinarith

lemma apply_mem_lowDegree [DecidableRel X.Adj] [DecidableRel H.Adj] [DecidableEq W]
    {U T : Finset α} {u y : α} {φ : α → V} {s δ ε : ℝ} (hsA : ∀ i, s ≤ #(A i))
    (hAs : ∀ i, #(A i) ≤ 2 * s) (hdisj : Pairwise (Disjoint on A))
    (hψ : ∀ i, #{x | ψ x = i} ≤ (1 - δ) * s) (hδ : 0 < δ) (hε : 0 ≤ ε) (hs : 0 < s)
    (hεT : 2 * ε ≤ (δ / 2) ^ #T * δ) (hφ : φ ∈ avoiding X H A ψ 𝓕 φ₀ (U.erase u))
    (hy : y ∈ U.erase u)
    (hT : (δ / 2) ^ #T * #(candidates X H A ψ U u φ ∅) ≤ #(candidates X H A ψ U u φ T))
    (hlt : #(candidates X H A ψ U u φ (insert y T)) <
      (δ / 2) ^ #T * (δ / 2) * #(candidates X H A ψ U u φ ∅)) :
    φ y ∈ lowDegree X A ψ u y ε δ (candidates X H A ψ U u φ T) := by
  obtain ⟨hφ, -⟩ := mem_avoiding.1 hφ
  have h₀ := le_card_candidates_empty (X := X) (H := H) (U := U) (u := u) hψ hsA hdisj
    fun x hx ↦ hφ.apply_mem hx
  rw [candidates_insert] at hlt
  rw [lowDegree, if_pos (by nlinarith [hAs (ψ u), (by positivity : (0 : ℝ) ≤ (δ / 2) ^ #T)])]
  exact mem_filter.2 ⟨hφ.apply_mem hy, by nlinarith⟩

lemma card_filter_card_candidates_lt_le [DecidableRel X.Adj] [DecidableRel H.Adj]
    [DecidableEq W] {U T : Finset α} {u : α} {s δ ε β : ℝ} (hsA : ∀ i, s ≤ #(A i))
    (hAs : ∀ i, #(A i) ≤ 2 * s) (hdisj : Pairwise (Disjoint on A))
    (hψ : ∀ i, #{x | ψ x = i} ≤ (1 - δ) * s)
    (hreg : ∀ x y, H.Adj x y →
      X.IsUniform ε (A (ψ x)) (A (ψ y)) ∧ δ ≤ X.edgeDensity (A (ψ x)) (A (ψ y))) (hδ : 0 < δ)
    (hδ₁ : δ ≤ 1) (hεδ : ε ≤ δ / 2) (hs : 0 < s) (hβ : 0 < β)
    (hU : ∀ y ∈ U.erase u, β * s * #(avoiding X H A ψ 𝓕 φ₀ ((U.erase u).erase y)) ≤
      #(avoiding X H A ψ 𝓕 φ₀ (U.erase u))) (hT : T ⊆ nbrs H U u) (hε : 2 * ε ≤ (δ / 2) ^ #T * δ) :
    #{φ ∈ avoiding X H A ψ 𝓕 φ₀ (U.erase u) |
      #(candidates X H A ψ U u φ T) < (δ / 2) ^ #T * #(candidates X H A ψ U u φ ∅)} ≤
        #T * (2 * ε / β) * #(avoiding X H A ψ 𝓕 φ₀ (U.erase u)) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert y T hy ih =>
    obtain ⟨hyT, hTT⟩ := insert_subset_iff.1 hT
    obtain ⟨hyU, hyu⟩ := mem_filter.1 hyT
    obtain ⟨huni, hden⟩ := hreg y u hyu.symm
    have hεT : 2 * ε ≤ (δ / 2) ^ #T * δ := by
      grw [hε, pow_le_pow_of_le_one (by positivity) (by linarith)
        (card_le_card (subset_insert y T))]
    have hsub : {φ ∈ avoiding X H A ψ 𝓕 φ₀ (U.erase u) |
        #(candidates X H A ψ U u φ (insert y T)) <
          (δ / 2) ^ #(insert y T) * #(candidates X H A ψ U u φ ∅)} ⊆
        {φ ∈ avoiding X H A ψ 𝓕 φ₀ (U.erase u) |
          #(candidates X H A ψ U u φ T) < (δ / 2) ^ #T * #(candidates X H A ψ U u φ ∅)} ∪
        {φ ∈ avoiding X H A ψ 𝓕 φ₀ (U.erase u) | φ y ∈ lowDegree X A ψ u y ε δ
          (candidates X H A ψ U u (((U.erase u).erase y).piecewise φ φ₀) T)} := by
      intro φ hφ
      obtain ⟨hφ, hlt⟩ := mem_filter.1 hφ
      rw [card_insert_of_notMem hy, pow_succ] at hlt
      rw [mem_union, mem_filter, mem_filter, candidates_piecewise_erase hyT hy hTT,
        or_iff_not_imp_left, not_and, not_lt]
      intro hTφ
      exact ⟨hφ, apply_mem_lowDegree hsA hAs hdisj hψ hδ huni.pos.le hs hεT hφ hyU (hTφ hφ) hlt⟩
    grw [hsub, card_union_le, Nat.cast_add, ih hTT hεT,
      card_filter_apply_mem_le fun φ' ↦ lowDegree X A ψ u y ε δ (candidates X H A ψ U u φ' T),
      Nat.cast_sum, sum_le_card_nsmul _ _ _ fun φ' _ ↦ card_lowDegree_le hAs huni hden hδ hεδ
        hs.le (candidates_subset U u φ' T), nsmul_eq_mul, card_insert_of_notMem hy]
    push_cast
    linarith [mul_mul_le_div_mul_of_mul_le hβ huni.pos.le (hU y hyU)]

open scoped Classical in

noncomputable def good (X : SimpleGraph V) [DecidableRel X.Adj] (H : SimpleGraph α)
    [DecidableRel H.Adj] (A : W → Finset V) (ψ : α → W) (𝓕 : Set (SimpleGraph V)) (φ₀ : α → V)
    (U : Finset α) (u : α) (δ : ℝ) : Finset (α → V) :=
  {φ ∈ avoiding X H A ψ 𝓕 φ₀ (U.erase u) |
    (δ / 2) ^ #(nbrs H U u) * #(candidates X H A ψ U u φ ∅) ≤
      #(candidates X H A ψ U u φ (nbrs H U u))}

lemma mul_two_mul_div_le {k Δ : ℕ} {ε β : ℝ} (hε₀ : 0 < ε) (hβ : 0 < β)
    (hεβ : 4 * Δ * ε ≤ β) (hk : k ≤ Δ) : k * (2 * ε / β) ≤ 1 / 2 := by
  rw [mul_div_assoc', div_le_iff₀ hβ]
  nlinarith [(Nat.cast_le (α := ℝ)).2 hk]

lemma card_avoiding_le_two_mul_card_good [DecidableRel X.Adj] [DecidableRel H.Adj]
    [DecidableEq W] {U : Finset α} {u : α} {s δ : ℝ} {Δ : ℕ} (hsA : ∀ i, s ≤ #(A i))
    (hAs : ∀ i, #(A i) ≤ 2 * s) (hdisj : Pairwise (Disjoint on A))
    (hψ : ∀ i, #{x | ψ x = i} ≤ (1 - δ) * s)
    (hreg : ∀ x y, H.Adj x y → X.IsUniform (epsilon δ Δ) (A (ψ x)) (A (ψ y)) ∧
      δ ≤ X.edgeDensity (A (ψ x)) (A (ψ y))) (hH : ∀ x, H.degree x ≤ Δ) (hΔ : 1 ≤ Δ) (hδ : 0 < δ)
    (hδ₁ : δ ≤ 1) (hs : 0 < s) (hP : ∀ U' ⊆ U.erase u, ∀ y ∈ U',
      beta δ Δ * s * #(avoiding X H A ψ 𝓕 φ₀ (U'.erase y)) ≤ #(avoiding X H A ψ 𝓕 φ₀ U')) :
    (#(avoiding X H A ψ 𝓕 φ₀ (U.erase u)) : ℝ) ≤ 2 * #(good X H A ψ 𝓕 φ₀ U u δ) := by
  classical
  have hT := card_nbrs_le hH U u
  have hbad := card_filter_card_candidates_lt_le (T := nbrs H U u) hsA hAs hdisj hψ hreg hδ hδ₁
    (epsilon_le_div_two hΔ hδ hδ₁) hs (beta_pos hδ) (hP _ subset_rfl) subset_rfl
    (by grw [two_mul_epsilon_le hΔ hδ hδ₁, pow_le_pow_of_le_one (by positivity) (by linarith) hT])
  have hsplit : (#(avoiding X H A ψ 𝓕 φ₀ (U.erase u)) : ℝ) ≤
      #{φ ∈ avoiding X H A ψ 𝓕 φ₀ (U.erase u) | #(candidates X H A ψ U u φ (nbrs H U u)) <
        (δ / 2) ^ #(nbrs H U u) * #(candidates X H A ψ U u φ ∅)} +
        #(good X H A ψ 𝓕 φ₀ U u δ) := by
    rw [← Nat.cast_add, Nat.cast_le]
    grw [← card_union_le]
    refine card_le_card ?_
    intro φ hφ
    simp only [good, mem_union, mem_filter, hφ, true_and]
    exact lt_or_ge _ _
  nlinarith [mul_le_mul_of_nonneg_right (mul_two_mul_div_le (epsilon_pos hΔ hδ) (beta_pos hδ)
    (four_mul_mul_epsilon_le hΔ hδ hδ₁) hT)
      (Nat.cast_nonneg (#(avoiding X H A ψ 𝓕 φ₀ (U.erase u))))]

lemma four_mul_beta_mul_le_card_candidates [DecidableRel X.Adj] [DecidableRel H.Adj]
    [DecidableEq W] {U : Finset α} {u : α} {s δ : ℝ} {Δ : ℕ} (hsA : ∀ i, s ≤ #(A i))
    (hdisj : Pairwise (Disjoint on A)) (hψ : ∀ i, #{x | ψ x = i} ≤ (1 - δ) * s)
    (hH : ∀ x, H.degree x ≤ Δ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hs : 0 < s) {φ : α → V}
    (hφ : φ ∈ good X H A ψ 𝓕 φ₀ U u δ) :
    4 * beta δ Δ * s ≤ #(candidates X H A ψ U u φ (nbrs H U u)) := by
  obtain ⟨hφ, h⟩ := mem_filter.1 hφ
  obtain ⟨hφ, -⟩ := mem_avoiding.1 hφ
  have h₀ := le_card_candidates_empty (X := X) (H := H) (U := U) (u := u) hψ hsA hdisj
    (fun x hx ↦ hφ.apply_mem hx)
  grw [← h, ← h₀, ← pow_le_pow_of_le_one (by positivity) (by linarith) (card_nbrs_le hH U u)]
  nlinarith [four_mul_beta_le (Δ := Δ) hδ, (by positivity : 0 ≤ (δ / 2) ^ Δ)]

lemma isPartialEmbedding_update [DecidableRel X.Adj] [DecidableRel H.Adj] {U : Finset α}
    {u : α} (hu : u ∈ U) {φ : α → V} {v : V} (hφ : φ ∈ avoiding X H A ψ 𝓕 φ₀ (U.erase u))
    (hv : v ∈ candidates X H A ψ U u φ (nbrs H U u)) :
    IsPartialEmbedding X H A ψ φ₀ U (update φ u v) ∧
      (U.erase u).piecewise (update φ u v) φ₀ ∈ avoiding X H A ψ 𝓕 φ₀ (U.erase u) := by
  obtain ⟨⟨hinj, hadj, hAφ, hout⟩, -⟩ := mem_avoiding.1 hφ
  obtain ⟨hvB, hvT⟩ := mem_filter.1 hv
  obtain ⟨hvA, hvim⟩ := mem_sdiff.1 hvB
  have hvT' (y) (hy : y ∈ U.erase u) (hyu : H.Adj u y) : X.Adj v (φ y) :=
    (hvT y (mem_filter.2 ⟨hy, hyu⟩)).symm
  have hne (x) (hx : x ∈ U.erase u) : φ x ≠ v := by
    intro h
    by_cases hxn : x ∈ nbrs H U u
    · exact (hvT x hxn).ne h
    · exact hvim (mem_image.2 ⟨x, mem_sdiff.2 ⟨hx, hxn⟩, h⟩)
  have hres : (U.erase u).piecewise (update φ u v) φ₀ = φ := by
    ext x
    grind [Finset.piecewise, update_apply]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x hx y hy hxy
    grind [Set.InjOn, update_apply]
  · intro x hx y hy hxy
    by_cases hxu : x = u
    · subst x
      rw [update_self, update_of_ne hxy.ne.symm]
      exact hvT' _ (mem_erase.mpr ⟨hxy.ne.symm, hy⟩) hxy
    by_cases hyu : y = u
    · subst y
      rw [update_self, update_of_ne hxu]
      exact (hvT' _ (mem_erase.mpr ⟨hxu, hx⟩) hxy.symm).symm
    rw [update_of_ne hxu, update_of_ne hyu]
    exact hadj _ (mem_erase.mpr ⟨hxu, hx⟩) _ (mem_erase.mpr ⟨hyu, hy⟩) hxy
  · intro x hx
    grind [update_apply]
  · intro x hx
    rw [update_of_ne (by grind), hout x (by grind)]
  rwa [hres]

noncomputable def extensions (X : SimpleGraph V) [DecidableRel X.Adj] (H : SimpleGraph α)
    [DecidableRel H.Adj] (A : W → Finset V) (ψ : α → W) (𝓕 : Set (SimpleGraph V)) (φ₀ : α → V)
    (U : Finset α) (u : α) (δ : ℝ) : Finset (α → V) :=
  ((good X H A ψ 𝓕 φ₀ U u δ).sigma fun φ ↦ candidates X H A ψ U u φ (nbrs H U u)).image
    fun ⟨φ, v⟩ ↦ update φ u v

lemma mem_extensions [DecidableRel X.Adj] [DecidableRel H.Adj] {U : Finset α} {u : α}
    (hu : u ∈ U) {δ : ℝ} {ξ : α → V} (hξ : ξ ∈ extensions X H A ψ 𝓕 φ₀ U u δ) :
    IsPartialEmbedding X H A ψ φ₀ U ξ ∧
      (U.erase u).piecewise ξ φ₀ ∈ avoiding X H A ψ 𝓕 φ₀ (U.erase u) := by
  obtain ⟨⟨φ, v⟩, hp, rfl⟩ := mem_image.1 hξ
  obtain ⟨hφ, hv⟩ := mem_sigma.1 hp
  obtain ⟨hφ, -⟩ := mem_filter.1 hφ
  exact isPartialEmbedding_update hu hφ hv

lemma two_mul_mul_card_avoiding_le_card_extensions [DecidableRel X.Adj] [DecidableRel H.Adj]
    [DecidableEq W] {U : Finset α} {u : α} {s δ : ℝ} {Δ : ℕ} (hsA : ∀ i, s ≤ #(A i))
    (hAs : ∀ i, #(A i) ≤ 2 * s) (hdisj : Pairwise (Disjoint on A))
    (hψ : ∀ i, #{x | ψ x = i} ≤ (1 - δ) * s)
    (hreg : ∀ x y, H.Adj x y → X.IsUniform (epsilon δ Δ) (A (ψ x)) (A (ψ y)) ∧
      δ ≤ X.edgeDensity (A (ψ x)) (A (ψ y))) (hH : ∀ x, H.degree x ≤ Δ) (hΔ : 1 ≤ Δ) (hδ : 0 < δ)
    (hδ₁ : δ ≤ 1) (hs : 0 < s) (hP : ∀ U' ⊆ U.erase u, ∀ y ∈ U',
      beta δ Δ * s * #(avoiding X H A ψ 𝓕 φ₀ (U'.erase y)) ≤ #(avoiding X H A ψ 𝓕 φ₀ U')) :
    2 * beta δ Δ * s * #(avoiding X H A ψ 𝓕 φ₀ (U.erase u)) ≤
      #(extensions X H A ψ 𝓕 φ₀ U u δ) := by
  rw [extensions, card_image_of_injOn, card_sigma, Nat.cast_sum]
  · grw [← card_nsmul_le_sum _ _ _ fun φ hφ ↦ four_mul_beta_mul_le_card_candidates
      hsA hdisj hψ hH hδ hδ₁ hs hφ, nsmul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left (card_avoiding_le_two_mul_card_good hsA hAs hdisj hψ hreg
      hH hΔ hδ hδ₁ hs hP (𝓕 := 𝓕) (φ₀ := φ₀)) (mul_pos (beta_pos (Δ := Δ) hδ) hs).le]
  rintro ⟨φ, v⟩ hp ⟨φ', v'⟩ hp' h
  simp only [coe_sigma, Set.mem_sigma_iff, good, coe_filter, Set.mem_ofPred_eq, mem_avoiding]
    at hp hp'
  obtain ⟨⟨⟨hφ, -⟩, -⟩, -⟩ := hp
  obtain ⟨⟨⟨hφ', -⟩, -⟩, -⟩ := hp'
  obtain rfl : v = v' := by simpa using congrFun h u
  congr
  ext x
  by_cases hx : x = u
  · rw [hx]
    exact (hφ.apply_eq_of_notMem (notMem_erase u U)).trans
      (hφ'.apply_eq_of_notMem (notMem_erase u U)).symm
  · simpa [hx] using congrFun h x

noncomputable abbrev vertexCount (F : SimpleGraph V) : ℕ := F.support.ncard

noncomputable abbrev componentCount (F : SimpleGraph V) : ℕ :=
  Nat.card (F.induce F.support).ConnectedComponent

end

section
variable {V α W : Type*} [Fintype α] [DecidableEq α]
  {X : SimpleGraph V} {H : SimpleGraph α} {A : W → Finset V} {ψ : α → W}
  {𝓕 : Set (SimpleGraph V)} {φ₀ : α → V}

lemma two_mul_componentCount_le [Finite V] (F : SimpleGraph V) :
    2 * componentCount F ≤ vertexCount F := by
  rw [vertexCount, ← Nat.card_coe_set_eq]
  refine two_mul_card_connectedComponent_le_card ?_
  rintro ⟨a, ha⟩
  obtain ⟨b, hab⟩ := F.mem_support.1 ha
  exact ⟨⟨b, F.mem_support.2 ⟨a, hab.symm⟩⟩, hab⟩

end

section
variable {V α W : Type*} [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]
  {X : SimpleGraph V} {H : SimpleGraph α} {A : W → Finset V} {ψ : α → W}
  {𝓕 : Set (SimpleGraph V)} {φ₀ : α → V}

open scoped Classical in

noncomputable def covering (X : SimpleGraph V) (H : SimpleGraph α) (A : W → Finset V)
    (ψ : α → W) (𝓕 : Set (SimpleGraph V)) (φ₀ : α → V) (U : Finset α) (u : α) (F : SimpleGraph V) :
    Finset (α → V) :=
  {ξ | IsPartialEmbedding X H A ψ φ₀ U ξ ∧
    (U.erase u).piecewise ξ φ₀ ∈ avoiding X H A ψ 𝓕 φ₀ (U.erase u) ∧ Covers H U ξ F}

lemma mem_covering {U : Finset α} {u : α} {F : SimpleGraph V} {ξ : α → V} :
    ξ ∈ covering X H A ψ 𝓕 φ₀ U u F ↔ IsPartialEmbedding X H A ψ φ₀ U ξ ∧
      (U.erase u).piecewise ξ φ₀ ∈ avoiding X H A ψ 𝓕 φ₀ (U.erase u) ∧ Covers H U ξ F := by
  simp [covering]

lemma exists_isHom_of_mem_covering {U : Finset α} {u : α} {F : SimpleGraph V} (hF : F ∈ 𝓕)
    {ξ : α → V} (hξ : ξ ∈ covering X H A ψ 𝓕 φ₀ U u F) :
    ∃ ζ : F.support → α, (∀ ⦃a b⦄, (F.induce F.support).Adj a b → H.Adj (ζ a) (ζ b)) ∧
      (∃ t, ζ t = u) ∧ ∀ t, ζ t ∈ U ∧ ξ (ζ t) = t := by
  obtain ⟨⟨hinj, -, -, -⟩, hres, hcov⟩ := mem_covering.1 hξ
  have hsurj (t : F.support) : ∃ x, x ∈ U ∧ ξ x = t := by
    obtain ⟨w, htw⟩ := F.mem_support.1 t.prop
    obtain ⟨x, hx, -, -, -, hxt, -⟩ := hcov htw
    exact ⟨x, hx, hxt⟩
  choose ζ hζU hζ using hsurj
  have key (x) (hx : x ∈ U) (t : F.support) (h : ξ x = t) : ζ t = x :=
    hinj (hζU t) hx ((hζ t).trans h.symm)
  refine ⟨ζ, ?_, ?_, fun t ↦ ⟨hζU t, hζ t⟩⟩
  · intro a b hab
    obtain ⟨x, hx, y, hy, hxy, hxa, hyb⟩ := hcov (comap_adj.1 hab)
    rw [key x hx a hxa, key y hy b hyb]
    exact hxy
  obtain ⟨-, hnc⟩ := mem_avoiding.1 hres
  simp only [Covers, not_forall, not_exists, not_and] at hnc
  obtain ⟨a, b, hab, hno⟩ := hnc F hF
  obtain ⟨x, hx, y, hy, hxy, hxa, hyb⟩ := hcov hab
  by_cases hxu : x = u
  · exact ⟨⟨a, F.mem_support.2 ⟨b, hab⟩⟩, (key x hx _ hxa).trans hxu⟩
  by_cases hyu : y = u
  · exact ⟨⟨b, F.mem_support.2 ⟨a, hab.symm⟩⟩, (key y hy _ hyb).trans hyu⟩
  exact (hno x (mem_erase.2 ⟨hxu, hx⟩) y (mem_erase.2 ⟨hyu, hy⟩) hxy
    (by simp [piecewise, hxu, hx, hxa]) (by simp [piecewise, hyu, hy, hyb])).elim

open scoped Classical in

lemma card_filter_covering_le_card_avoiding_sdiff {U : Finset α} {u : α} {F : SimpleGraph V}
    (ζ : F.support → α) (hu : ∃ t, ζ t = u) :
    #{ξ ∈ covering X H A ψ 𝓕 φ₀ U u F | ∀ t, ζ t ∈ U ∧ ξ (ζ t) = (t : V)} ≤
      #(avoiding X H A ψ 𝓕 φ₀ (U \ univ.image ζ)) := by
  refine card_le_card_of_injOn (fun ξ ↦ (U \ univ.image ζ).piecewise ξ φ₀) ?_ ?_
  · intro ξ hξ
    simp only [mem_filter, mem_coe, mem_covering] at hξ
    obtain ⟨⟨-, hres, -⟩, -⟩ := hξ
    refine piecewise_mem_avoiding (by grind) hres ?_
    intro x hx
    rw [piecewise_eq_of_mem _ _ _ (by grind)]
  · intro ξ hξ ξ' hξ' h
    simp only [coe_filter, Set.mem_ofPred_eq, mem_covering] at hξ hξ'
    obtain ⟨⟨hξ, -⟩, hξζ⟩ := hξ
    obtain ⟨⟨hξ', -⟩, hξ'ζ⟩ := hξ'
    ext x
    by_cases hx : x ∈ U \ univ.image ζ
    · simpa [piecewise_eq_of_mem _ _ _ hx] using congrFun h x
    by_cases hxT : x ∈ univ.image ζ
    · obtain ⟨t, -, rfl⟩ := mem_image.1 hxT
      grind
    · rw [hξ.apply_eq_of_notMem (by grind), hξ'.apply_eq_of_notMem (by grind)]

open scoped Classical in

lemma card_filter_covering_le_div {U : Finset α} {u : α} {b : ℝ} (hb : 0 < b)
    (hP : ∀ U' ⊆ U.erase u, ∀ y ∈ U',
      b * #(avoiding X H A ψ 𝓕 φ₀ (U'.erase y)) ≤ #(avoiding X H A ψ 𝓕 φ₀ U')) {F : SimpleGraph V}
    (ζ : F.support → α) (hu : ∃ t, ζ t = u) :
    #{ξ ∈ covering X H A ψ 𝓕 φ₀ U u F | ∀ t, ζ t ∈ U ∧ ξ (ζ t) = (t : V)} ≤
      #(avoiding X H A ψ 𝓕 φ₀ (U.erase u)) / b ^ (vertexCount F - 1) := by
  obtain hne | ⟨ξ₀, hξ₀⟩ := Finset.eq_empty_or_nonempty
    {ξ ∈ covering X H A ψ 𝓕 φ₀ U u F | ∀ t, ζ t ∈ U ∧ ξ (ζ t) = (t : V)}
  · rw [hne, card_empty, Nat.cast_zero]
    positivity
  obtain ⟨-, hξ₀⟩ := mem_filter.1 hξ₀
  choose hζU hζ using hξ₀
  have hpow := pow_mul_card_avoiding_sdiff_le hb.le hP (S := (univ.image ζ).erase u) (by grind)
  rw [(by grind : U.erase u \ (univ.image ζ).erase u = U \ univ.image ζ),
    card_erase_of_mem (by simpa using hu),
    card_image_of_injective _ fun t t' h ↦ Subtype.ext (by grind), card_univ,
    ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at hpow
  rw [le_div_iff₀ (by positivity), mul_comm]
  grw [card_filter_covering_le_card_avoiding_sdiff ζ hu]
  exact hpow

end

section
variable {V α W : Type*} [DecidableEq V] [Fintype α]
  {X : SimpleGraph V} {H : SimpleGraph α} {A : W → Finset V} {ψ : α → W}
  {𝓕 : Set (SimpleGraph V)} {φ₀ : α → V}

lemma card_filter_mem_le [DecidableEq W] {δ s : ℝ} (hψ : ∀ i, #{x | ψ x = i} ≤ (1 - δ) * s)
    (hdisj : Pairwise (Disjoint on A)) (hδ : 0 ≤ δ) (hs : 0 ≤ s) (t : V) :
    #{x | t ∈ A (ψ x)} ≤ ⌊s⌋₊ := by
  refine Nat.le_floor ?_
  by_cases h : ∃ x, t ∈ A (ψ x)
  · obtain ⟨x₀, hx₀⟩ := h
    grw [card_le_card (t := {x | ψ x = ψ x₀}) ?_, hψ (ψ x₀)]
    · nlinarith
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    by_contra hne
    exact Finset.disjoint_left.1 (hdisj hne) hx hx₀
  · simpa [not_exists.1 h] using hs

end

section
variable {V α W : Type*} [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]
  {X : SimpleGraph V} {H : SimpleGraph α} {A : W → Finset V} {ψ : α → W}
  {𝓕 : Set (SimpleGraph V)} {φ₀ : α → V}

open scoped Classical in

lemma card_covering_le [DecidableRel H.Adj] [DecidableEq W] {U : Finset α} {u : α}
    {s δ β : ℝ} {Δ : ℕ} (hψ : ∀ i, #{x | ψ x = i} ≤ (1 - δ) * s) (hdisj : Pairwise (Disjoint on A))
    (hδ : 0 ≤ δ) (hs : 0 < s) (hβ : 0 < β) (hH : ∀ x, H.degree x ≤ Δ)
    (hP : ∀ U' ⊆ U.erase u, ∀ y ∈ U',
      β * s * #(avoiding X H A ψ 𝓕 φ₀ (U'.erase y)) ≤ #(avoiding X H A ψ 𝓕 φ₀ U'))
    {F : SimpleGraph V} (hF : F ∈ 𝓕) :
    #(covering X H A ψ 𝓕 φ₀ U u F) ≤ vertexCount F * s ^ (componentCount F - 1) *
      Δ ^ (vertexCount F - componentCount F) / (β * s) ^ (vertexCount F - 1) *
        #(avoiding X H A ψ 𝓕 φ₀ (U.erase u)) := by
  set Z : Finset (F.support → α) := {ζ | (∀ ⦃a b⦄, (F.induce F.support).Adj a b →
    H.Adj (ζ a) (ζ b)) ∧ (∀ t : F.support, ζ t ∈ ({x | (t : V) ∈ A (ψ x)} : Finset α)) ∧
      ∃ t, ζ t = u}
  have hcov : covering X H A ψ 𝓕 φ₀ U u F ⊆ Z.biUnion fun ζ ↦
      {ξ ∈ covering X H A ψ 𝓕 φ₀ U u F | ∀ t, ζ t ∈ U ∧ ξ (ζ t) = (t : V)} := by
    intro ξ hξ
    obtain ⟨ζ, hζ, hu, hζξ⟩ := exists_isHom_of_mem_covering hF hξ
    obtain ⟨hξe, -⟩ := mem_covering.1 hξ
    refine mem_biUnion.2 ⟨ζ, mem_filter.2 ⟨mem_univ _, hζ, ?_, hu⟩, mem_filter.2 ⟨hξ, hζξ⟩⟩
    intro t
    obtain ⟨htU, htξ⟩ := hζξ t
    exact mem_filter.2 ⟨mem_univ _, htξ ▸ hξe.apply_mem htU⟩
  have hZ : #Z ≤ vertexCount F * (⌊s⌋₊ ^ (componentCount F - 1) *
      Δ ^ (vertexCount F - componentCount F)) := by
    rw [← Set.ncard_coe_finset, coe_filter_univ]
    grw [ncard_setOf_isHom_forall_mem_exists_apply_eq_le (G := F.induce F.support) hH
      (fun t ↦ card_filter_mem_le hψ hdisj hδ hs.le t) u, Nat.card_coe_set_eq]
  have hFib (ζ) (hζ : ζ ∈ Z) := by
    obtain ⟨-, -, -, hu⟩ := mem_filter.1 hζ
    exact card_filter_covering_le_div (mul_pos hβ hs) hP ζ hu
  grw [hcov, card_biUnion_le, Nat.cast_sum, sum_le_card_nsmul _ _ _ hFib, nsmul_eq_mul,
    Nat.cast_le.2 hZ]
  push_cast
  grw [Nat.floor_le hs.le]
  apply le_of_eq
  ring

lemma mul_div_pow_le {f c Δ : ℕ} {s ε β N : ℝ} (hc : 1 ≤ c) (hcf : 2 * c ≤ f) (hs : 0 < s)
    (hβ : 0 < β) (hβ₁ : β ≤ 1) (hε : 0 ≤ ε) (hεΔ : 16 * ε * Δ ≤ β ^ 2)
    (hN : N ≤ (ε * s) ^ (f - c + 1)) :
    N * (f * s ^ (c - 1) * Δ ^ (f - c) / (β * s) ^ (f - 1)) ≤ ε * s * (f * (1 / 4) ^ f) := by
  obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by grind⟩
  obtain ⟨d, rfl⟩ : ∃ d, f = 2 * c + 2 + d := ⟨f - (2 * c + 2), by grind⟩
  rw [(by grind : 2 * c + 2 + d - (c + 1) + 1 = c + d + 2)] at hN
  rw [(by grind : c + 1 - 1 = c), (by grind : 2 * c + 2 + d - (c + 1) = c + 1 + d),
    (by grind : 2 * c + 2 + d - 1 = 2 * c + 1 + d)]
  calc N * ((2 * c + 2 + d : ℕ) * s ^ c * Δ ^ (c + 1 + d) / (β * s) ^ (2 * c + 1 + d))
      ≤ (ε * s) ^ (c + d + 2) *
          ((2 * c + 2 + d : ℕ) * s ^ c * Δ ^ (c + 1 + d) / (β * s) ^ (2 * c + 1 + d)) := by
        gcongr
    _ = ε * s * (2 * c + 2 + d : ℕ) * (16 * ε * Δ) ^ (c + 1 + d) /
          (16 ^ (c + 1 + d) * β ^ (2 * c + 1 + d)) := by
        field_simp
        ring
    _ ≤ ε * s * (2 * c + 2 + d : ℕ) * (β ^ 2) ^ (c + 1 + d) /
          (16 ^ (c + 1 + d) * β ^ (2 * c + 1 + d)) := by
        gcongr
    _ = ε * s * ((2 * c + 2 + d : ℕ) * (1 / 16) ^ (c + 1 + d) * β ^ (d + 1)) := by
        rw [one_div_pow]
        field_simp
        ring
    _ ≤ ε * s * ((2 * c + 2 + d : ℕ) * (1 / 4) ^ (2 * c + 2 + d)) := by
        grw [pow_le_one₀ hβ.le hβ₁, mul_one,
          (by norm_num [pow_mul] : (1 / 16 : ℝ) ^ (c + 1 + d) = (1 / 4) ^ (2 * (c + 1 + d))),
          pow_le_pow_of_le_one (by norm_num) (by norm_num)
            (by grind : 2 * c + 2 + d ≤ 2 * (c + 1 + d))]

end

section
variable {V α W : Type*} [Fintype α] [DecidableEq α]
  {X : SimpleGraph V} {H : SimpleGraph α} {A : W → Finset V} {ψ : α → W}
  {𝓕 : Set (SimpleGraph V)} {φ₀ : α → V}

lemma sum_filter_vertexCount_componentCount_le [Finite V] {s ε β : ℝ} {Δ f c : ℕ}
    (hs : 0 < s) (hβ : 0 < β) (hβ₁ : β ≤ 1) (hε : 0 ≤ ε) (hεΔ : 16 * ε * Δ ≤ β ^ 2)
    (h𝓕 : {F ∈ 𝓕 | vertexCount F = f ∧ componentCount F = c}.ncard ≤ (ε * s) ^ (f - c + 1))
    (hc : 1 ≤ c) (hcf : 2 * c ≤ f) :
    ∑ F ∈ (Set.toFinite 𝓕).toFinset with vertexCount F = f ∧ componentCount F = c,
      vertexCount F * s ^ (componentCount F - 1) * Δ ^ (vertexCount F - componentCount F) /
        (β * s) ^ (vertexCount F - 1) ≤ ε * s * (f * (1 / 4) ^ f) := by
  classical
  rw [sum_eq_card_nsmul (b := f * s ^ (c - 1) * Δ ^ (f - c) / (β * s) ^ (f - 1)), nsmul_eq_mul,
    ← Set.ncard_coe_finset, coe_filter]
  · simp only [Set.Finite.mem_toFinset]
    exact mul_div_pow_le hc hcf hs hβ hβ₁ hε hεΔ h𝓕
  intro F hF
  obtain ⟨-, rfl, rfl⟩ := mem_filter.1 hF
  rfl

lemma sum_le_of_ncard_le [Finite V] (hbot : ⊥ ∉ 𝓕) {s ε β : ℝ} {Δ : ℕ} (hs : 0 < s)
    (hβ : 0 < β) (hβ₁ : β ≤ 1) (hε : 0 ≤ ε) (hεΔ : 16 * ε * Δ ≤ β ^ 2)
    (h𝓕 : ∀ f c, 0 < f → 0 < c →
      {F ∈ 𝓕 | vertexCount F = f ∧ componentCount F = c}.ncard ≤ (ε * s) ^ (f - c + 1)) :
    ∑ F ∈ (Set.toFinite 𝓕).toFinset, vertexCount F * s ^ (componentCount F - 1) *
      Δ ^ (vertexCount F - componentCount F) / (β * s) ^ (vertexCount F - 1) ≤ ε * s := by
  classical
  have hkey : ∀ F ∈ (Set.toFinite 𝓕).toFinset, (⟨vertexCount F, componentCount F⟩ : (_ : ℕ) × ℕ) ∈
      (range (Nat.card V + 1)).sigma fun f ↦ Icc 1 (f / 2) := by
    intro F hF
    obtain ⟨a, b, hab⟩ := ne_bot_iff_exists_adj.1
      fun h ↦ hbot (h ▸ (Set.Finite.mem_toFinset _).1 hF)
    have : Nonempty (F.induce F.support).ConnectedComponent :=
      ⟨(F.induce F.support).connectedComponentMk ⟨a, F.mem_support.2 ⟨b, hab⟩⟩⟩
    exact mem_sigma.2 ⟨mem_range.2 (Nat.lt_succ_of_le (Set.ncard_le_card _)),
      mem_Icc.2 ⟨Nat.card_pos, (Nat.le_div_iff_mul_le two_pos).2
        (by grind [two_mul_componentCount_le F])⟩⟩
  rw [← sum_fiberwise_of_maps_to hkey]
  calc _ ≤ ∑ ⟨f, _⟩ ∈ (range (Nat.card V + 1)).sigma fun f ↦ Icc 1 (f / 2),
          ε * s * (f * (1 / 4) ^ f) := by
        apply sum_le_sum
        rintro ⟨f, c⟩ hp
        obtain ⟨-, hc⟩ := mem_sigma.1 hp
        obtain ⟨hc, hcf⟩ := mem_Icc.1 hc
        simp only [Sigma.mk.inj_iff, heq_eq_eq]
        exact sum_filter_vertexCount_componentCount_le hs hβ hβ₁ hε hεΔ
          (h𝓕 f c (by grind) hc) hc (by grind [Nat.le_div_iff_mul_le two_pos])
    _ = ε * s * ∑ f ∈ range (Nat.card V + 1), ((f / 2 : ℕ) : ℝ) * (f * (1 / 4) ^ f) := by
        rw [sum_sigma, mul_sum]
        congr with f
        rw [sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
        ring
    _ ≤ ε * s * ∑ f ∈ range (Nat.card V + 1), (f : ℝ) ^ 2 * (1 / 4) ^ f := by
        gcongr ε * s * ?_
        apply sum_le_sum
        intro f _
        rw [sq, mul_assoc]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_le_self f 2) (by positivity)
    _ ≤ ε * s * (1 / 4 * (1 + 1 / 4) / (1 - 1 / 4) ^ 3) := by
        gcongr
        let R (n : ℕ) : ℝ := (4 / 3 * (n : ℝ) ^ 2 + 8 / 9 * n + 20 / 27) * (1 / 4) ^ n
        have heq (n : ℕ) :
            (∑ i ∈ range n, (i : ℝ) ^ 2 * (1 / 4) ^ i) + R n = 20 / 27 := by
          induction n with
          | zero => norm_num [R]
          | succ n ih =>
            rw [sum_range_succ, add_assoc, ← ih]
            congr 1
            dsimp [R]
            rw [pow_succ]
            push_cast
            ring
        have hR : 0 ≤ R (Nat.card V + 1) := by unfold R; positivity
        linarith [heq (Nat.card V + 1)]
    _ ≤ ε * s := by
        apply mul_le_of_le_one_right (by positivity)
        norm_num

end

section
variable {V α W : Type*} [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]
  {X : SimpleGraph V} {H : SimpleGraph α} {A : W → Finset V} {ψ : α → W}
  {𝓕 : Set (SimpleGraph V)} {φ₀ : α → V}

open scoped Classical in

lemma card_filter_exists_covers_le [DecidableRel H.Adj] [DecidableEq W] {U : Finset α}
    {u : α} {s δ ε β : ℝ} {Δ : ℕ} (hψ : ∀ i, #{x | ψ x = i} ≤ (1 - δ) * s)
    (hdisj : Pairwise (Disjoint on A)) (hδ : 0 ≤ δ) (hs : 0 < s) (hβ : 0 < β) (hβ₁ : β ≤ 1)
    (hε : 0 ≤ ε) (hεΔ : 16 * ε * Δ ≤ β ^ 2) (hH : ∀ x, H.degree x ≤ Δ) (hbot : ⊥ ∉ 𝓕)
    (h𝓕 : ∀ f c, 0 < f → 0 < c →
      {F ∈ 𝓕 | vertexCount F = f ∧ componentCount F = c}.ncard ≤ (ε * s) ^ (f - c + 1))
    (hP : ∀ U' ⊆ U.erase u, ∀ y ∈ U',
      β * s * #(avoiding X H A ψ 𝓕 φ₀ (U'.erase y)) ≤ #(avoiding X H A ψ 𝓕 φ₀ U'))
    {𝓔 : Finset (α → V)} (h𝓔 : ∀ ξ ∈ 𝓔, IsPartialEmbedding X H A ψ φ₀ U ξ ∧
      (U.erase u).piecewise ξ φ₀ ∈ avoiding X H A ψ 𝓕 φ₀ (U.erase u)) :
    #{ξ ∈ 𝓔 | ∃ F ∈ 𝓕, Covers H U ξ F} ≤ ε * s * #(avoiding X H A ψ 𝓕 φ₀ (U.erase u)) := by
  have hsub : {ξ ∈ 𝓔 | ∃ F ∈ 𝓕, Covers H U ξ F} ⊆
      (Set.toFinite 𝓕).toFinset.biUnion (covering X H A ψ 𝓕 φ₀ U u) := by
    intro ξ hξ
    obtain ⟨hξ𝓔, F, hF, hcov⟩ := mem_filter.1 hξ
    obtain ⟨hξ, hres⟩ := h𝓔 ξ hξ𝓔
    exact mem_biUnion.2 ⟨F, (Set.Finite.mem_toFinset _).2 hF, mem_covering.2 ⟨hξ, hres, hcov⟩⟩
  grw [hsub, card_biUnion_le, Nat.cast_sum, sum_le_sum fun F hF ↦ card_covering_le hψ hdisj hδ hs
    hβ hH hP ((Set.Finite.mem_toFinset _).1 hF), ← sum_mul,
    sum_le_of_ncard_le hbot hs hβ hβ₁ hε hεΔ h𝓕]

lemma mul_card_avoiding_erase_le_of_forall_ssubset [DecidableRel X.Adj] [DecidableRel H.Adj]
    [DecidableEq W] {U : Finset α} {u : α} (hu : u ∈ U) {s δ : ℝ} {Δ : ℕ} (hsA : ∀ i, s ≤ #(A i))
    (hAs : ∀ i, #(A i) ≤ 2 * s) (hdisj : Pairwise (Disjoint on A))
    (hψ : ∀ i, #{x | ψ x = i} ≤ (1 - δ) * s)
    (hreg : ∀ x y, H.Adj x y → X.IsUniform (epsilon δ Δ) (A (ψ x)) (A (ψ y)) ∧
      δ ≤ X.edgeDensity (A (ψ x)) (A (ψ y))) (hH : ∀ x, H.degree x ≤ Δ) (hbot : ⊥ ∉ 𝓕)
    (h𝓕 : ∀ f c, 0 < f → 0 < c → {F ∈ 𝓕 | vertexCount F = f ∧ componentCount F = c}.ncard ≤
      (epsilon δ Δ * s) ^ (f - c + 1)) (hΔ : 1 ≤ Δ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hs : 0 < s)
    (IH : ∀ U' ⊂ U, ∀ y ∈ U',
      beta δ Δ * s * #(avoiding X H A ψ 𝓕 φ₀ (U'.erase y)) ≤ #(avoiding X H A ψ 𝓕 φ₀ U')) :
    beta δ Δ * s * #(avoiding X H A ψ 𝓕 φ₀ (U.erase u)) ≤ #(avoiding X H A ψ 𝓕 φ₀ U) := by
  classical
  have hP : ∀ U' ⊆ U.erase u, ∀ y ∈ U',
      beta δ Δ * s * #(avoiding X H A ψ 𝓕 φ₀ (U'.erase y)) ≤ #(avoiding X H A ψ 𝓕 φ₀ U') :=
    fun U' h ↦ IH U' (h.trans_ssubset (erase_ssubset hu))
  have hgood : {ξ ∈ extensions X H A ψ 𝓕 φ₀ U u δ | ¬ ∃ F ∈ 𝓕, Covers H U ξ F} ⊆
      avoiding X H A ψ 𝓕 φ₀ U := by
    intro ξ hξ
    obtain ⟨hξ, hF⟩ := mem_filter.1 hξ
    obtain ⟨hξ, -⟩ := mem_extensions hu hξ
    simp only [not_exists, not_and] at hF
    exact mem_avoiding.2 ⟨hξ, hF⟩
  have hsplit := card_filter_add_card_filter_not (s := extensions X H A ψ 𝓕 φ₀ U u δ)
    (fun ξ ↦ ∃ F ∈ 𝓕, Covers H U ξ F)
  rify at hsplit
  grw [← card_le_card hgood]
  nlinarith [two_mul_mul_card_avoiding_le_card_extensions hsA hAs hdisj hψ hreg hH hΔ hδ hδ₁ hs
    hP (𝓕 := 𝓕) (φ₀ := φ₀), card_filter_exists_covers_le hψ hdisj hδ.le hs (beta_pos hδ)
    (beta_le_one hδ hδ₁) (epsilon_pos hΔ hδ).le (sixteen_mul_epsilon_mul hΔ δ).le hH hbot h𝓕
    hP (𝓔 := extensions X H A ψ 𝓕 φ₀ U u δ) fun ξ hξ ↦ mem_extensions hu hξ,
    sixteen_mul_epsilon_le hΔ hδ hδ₁, epsilon_pos hΔ hδ,
    (Nat.cast_nonneg #(avoiding X H A ψ 𝓕 φ₀ (U.erase u)) : (0 : ℝ) ≤ _)]

lemma mul_card_avoiding_erase_le [DecidableRel X.Adj] [DecidableRel H.Adj] [DecidableEq W]
    {s δ : ℝ} {Δ : ℕ} (hsA : ∀ i, s ≤ #(A i)) (hAs : ∀ i, #(A i) ≤ 2 * s)
    (hdisj : Pairwise (Disjoint on A)) (hψ : ∀ i, #{x | ψ x = i} ≤ (1 - δ) * s)
    (hreg : ∀ x y, H.Adj x y → X.IsUniform (epsilon δ Δ) (A (ψ x)) (A (ψ y)) ∧
      δ ≤ X.edgeDensity (A (ψ x)) (A (ψ y))) (hH : ∀ x, H.degree x ≤ Δ) (hbot : ⊥ ∉ 𝓕)
    (h𝓕 : ∀ f c, 0 < f → 0 < c → {F ∈ 𝓕 | vertexCount F = f ∧ componentCount F = c}.ncard ≤
      (epsilon δ Δ * s) ^ (f - c + 1)) (hΔ : 1 ≤ Δ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hs : 0 < s)
    (U : Finset α) {u : α} (hu : u ∈ U) :
    beta δ Δ * s * #(avoiding X H A ψ 𝓕 φ₀ (U.erase u)) ≤ #(avoiding X H A ψ 𝓕 φ₀ U) := by
  induction U using Finset.strongInduction generalizing u with
  | H U ih =>
    exact mul_card_avoiding_erase_le_of_forall_ssubset hu hsA hAs hdisj hψ hreg hH hbot h𝓕 hΔ hδ
      hδ₁ hs ih

end

section
variable {V α W : Type*} [Fintype α]
  {X : SimpleGraph V} {H : SimpleGraph α} {A : W → Finset V} {ψ : α → W}
  {𝓕 : Set (SimpleGraph V)} {φ₀ : α → V}

lemma exists_copy_forall_not_le_map_of_isUniform [Finite V] [DecidableRel X.Adj]
    [DecidableRel H.Adj] [DecidableEq W] {K : SimpleGraph W} {δ s : ℝ} {Δ : ℕ}
    (h𝓕 : ∀ f c, 0 < f → 0 < c → {F ∈ 𝓕 | F.support.ncard = f ∧
      Nat.card (F.induce F.support).ConnectedComponent = c}.ncard ≤ (epsilon δ Δ * s) ^ (f - c + 1))
    (hbot : ⊥ ∉ 𝓕) (hH : ∀ x, H.degree x ≤ Δ) (ψ : H →g K) (hψ : ∀ i, #{x | ψ x = i} ≤ (1 - δ) * s)
    (hA : ∀ i, s ≤ #(A i) ∧ #(A i) ≤ 2 * s) (hdisj : Pairwise (Disjoint on A))
    (hK : ∀ i j, K.Adj i j → X.IsUniform (epsilon δ Δ) (A i) (A j) ∧ δ ≤ X.edgeDensity (A i) (A j))
    (hΔ : 1 ≤ Δ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hs : 0 < s) :
    ∃ f : H.Copy X, ∀ F ∈ 𝓕, ¬ F ≤ H.map f := by
  classical
  obtain ⟨_⟩ := nonempty_fintype V
  obtain ⟨hsA, hAs⟩ := forall_and.1 hA
  choose φ₀ _ using fun x ↦
    card_pos.1 (by exact_mod_cast hs.trans_le (hsA (ψ x)) : 0 < #(A (ψ x)))
  have hreg (x y) (hxy : H.Adj x y) := hK (ψ x) (ψ y) (ψ.map_adj hxy)
  have hcard := pow_mul_card_avoiding_sdiff_le (mul_pos (beta_pos hδ) hs).le (U := univ)
    (S := univ) (fun U' _ u hu ↦ mul_card_avoiding_erase_le (φ₀ := φ₀) hsA hAs hdisj hψ hreg hH
      hbot h𝓕 hΔ hδ hδ₁ hs U' hu) subset_rfl
  rw [sdiff_self] at hcard
  obtain ⟨φ, hφ⟩ : (avoiding X H A ψ 𝓕 φ₀ univ).Nonempty := by
    rw [← card_pos, ← Nat.cast_pos (α := ℝ)]
    grw [← hcard]
    exact mul_pos (pow_pos (mul_pos (beta_pos hδ) hs) _)
      (by exact_mod_cast card_pos.2 ⟨φ₀, mem_avoiding_empty hbot⟩)
  obtain ⟨⟨hinj, hadj, -, -⟩, hF⟩ := mem_avoiding.1 hφ
  refine ⟨⟨⟨φ, fun hxy ↦ hadj _ (mem_univ _) _ (mem_univ _) hxy⟩,
    fun x y h ↦ hinj (mem_coe.2 (mem_univ x)) (mem_coe.2 (mem_univ y)) h⟩, ?_⟩
  intro F hF' hle
  refine hF F hF' ?_
  intro a b hab
  obtain ⟨-, x, y, hxy, rfl, rfl⟩ := (map_adj' _ _ _ _).1 (hle hab)
  exact ⟨x, mem_univ _, y, mem_univ _, hxy, rfl, rfl⟩

end

end SimpleGraph
end

-- BddDegreeSizeRamseyViaContainers.Supersaturation.Family
section

open Finset

namespace BddDegreeSizeRamseyViaContainers.Supersaturation

variable {Δ : ℕ} {α : ℝ}

lemma delta_pos (hα : 0 < α) : 0 < delta α := by
  unfold delta
  positivity

lemma delta_le (α : ℝ) : delta α ≤ 1 / 16 := by
  unfold delta
  linarith [min_le_right α 1]

lemma epsilon_pos (hΔ : 1 ≤ Δ) (hα : 0 < α) : 0 < epsilon Δ α :=
  AvoidingEmbedding.epsilon_pos hΔ (delta_pos hα)

lemma epsilon_le (hΔ : 1 ≤ Δ) (hα : 0 < α) : epsilon Δ α ≤ delta α / 2 :=
  AvoidingEmbedding.epsilon_le_div_two hΔ (delta_pos hα) ((delta_le α).trans (by norm_num))

lemma epsilon_le_one_sub_delta (hΔ : 1 ≤ Δ) (hα : 0 < α) : epsilon Δ α ≤ 1 - delta α := by
  linarith [epsilon_le hΔ hα, delta_le α]

lemma epsilon_le_one (hΔ : 1 ≤ Δ) (hα : 0 < α) : epsilon Δ α ≤ 1 := by
  linarith [epsilon_le_one_sub_delta hΔ hα, delta_pos hα]

lemma M_pos (Δ : ℕ) (α : ℝ) : 0 < M Δ α := SzemerediRegularity.bound_pos _ _

lemma C_pos (hΔ : 1 ≤ Δ) (hα : 0 < α) : 0 < C Δ α := by
  have := epsilon_pos hΔ hα
  have := M_pos Δ α
  unfold C
  positivity

lemma two_mul_M_le_of_C_mul_le (hΔ : 1 ≤ Δ) (hα : 0 < α) {n N : ℕ} (hn : 0 < n)
    (h : C Δ α * n ≤ N) : 2 * M Δ α ≤ N := by
  have hε := epsilon_pos hΔ hα
  rw [← Nat.cast_le (α := ℝ), Nat.cast_mul, Nat.cast_ofNat]
  grw [← h, C, ← (Nat.one_le_cast.2 hn : (1 : ℝ) ≤ n), mul_one, le_div_iff₀ hε,
    epsilon_le_one hΔ hα, mul_one]

lemma le_epsilon_mul_of_C_mul_le (hΔ : 1 ≤ Δ) (hα : 0 < α) {n N s : ℕ}
    (h : C Δ α * n ≤ N) (hN : N ≤ 2 * M Δ α * s) : n ≤ epsilon Δ α * s := by
  have : (0 : ℝ) < M Δ α := by exact_mod_cast M_pos Δ α
  grw [(by exact_mod_cast hN : (N : ℝ) ≤ 2 * M Δ α * s), C, div_mul_eq_mul_div,
    div_le_iff₀ (epsilon_pos hΔ hα)] at h
  nlinarith

lemma four_div_le_of_ceil_le {ε : ℝ} {k : ℕ} (h : ⌈1 / ε⌉₊ ≤ k) : 4 / (4 * ε) ≤ k := by
  grw [← h, ← Nat.le_ceil]
  exact le_of_eq (by field_simp)

lemma six_mul_epsilon_add_four_mul_delta_mul_sq_le (hΔ : 1 ≤ Δ) (hα : 0 < α) {N : ℕ}
    (hN : 2 ≤ N) : (6 * epsilon Δ α + 4 * delta α) * N ^ 2 ≤ 2 * α * N.choose 2 := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hm : 0 < min α 1 := by positivity
  rw [Nat.cast_choose_two]
  grw [epsilon_le hΔ hα]
  unfold delta
  nlinarith [mul_le_mul_of_nonneg_right (min_le_left α 1) (by nlinarith : (0 : ℝ) ≤ N * (N - 1)),
    mul_nonneg hm.le (by nlinarith : (0 : ℝ) ≤ N * (N - 2)),
    mul_pos hm (by positivity : (0 : ℝ) < N)]

end BddDegreeSizeRamseyViaContainers.Supersaturation

namespace SimpleGraph

open BddDegreeSizeRamseyViaContainers.Supersaturation

section
variable {V W U : Type*} {K : SimpleGraph W}
  {X : SimpleGraph V} {H : SimpleGraph U}
  {𝓕 : Set (SimpleGraph V)} {Δ n : ℕ} {α : ℝ}

lemma exists_copy_forall_not_le_map_of_isEmpty [IsEmpty U] (hbot : ⊥ ∉ 𝓕) :
    ∃ f : H.Copy X, ∀ F ∈ 𝓕, ¬ F ≤ H.map f := by
  refine ⟨⟨⟨isEmptyElim, fun {a} ↦ isEmptyElim a⟩, fun a ↦ isEmptyElim a⟩, ?_⟩
  intro F hF hle
  apply hbot
  convert hF
  ext a b
  simp only [bot_adj, false_iff]
  intro hab
  obtain ⟨-, x, -⟩ := (map_adj' _ _ _ _).1 (hle hab)
  exact isEmptyElim x

end

section
variable {V W U : Type*} [Fintype V] [Fintype U] {K : SimpleGraph W}
  {X : SimpleGraph V} [DecidableRel X.Adj] {H : SimpleGraph U} [DecidableRel H.Adj]
  {𝓕 : Set (SimpleGraph V)} {Δ n : ℕ} {α : ℝ}

lemma not_free_regularityReduced_of_deleteFar [DecidableEq V] (hΔ : 1 ≤ Δ) (hα : 0 < α)
    (hN : 2 ≤ Fintype.card V) {P : Finpartition (univ : Finset V)} (hP : P.IsEquipartition)
    (hPu : P.IsUniform X (epsilon Δ α)) (hPl : ⌈1 / epsilon Δ α⌉₊ ≤ #P.parts)
    (hX : X.DeleteFar (fun G ↦ K.Free G) (α * (Fintype.card V).choose 2)) :
    ¬ K.Free (X.regularityReduced P (epsilon Δ α) (delta α)) := by
  have : Nonempty V := Fintype.card_pos_iff.1 (by grind)
  have hε := epsilon_pos hΔ hα
  intro hfree
  linarith [card_edgeFinset_sub_card_edgeFinset_regularityReduced_lt (δ := delta α) hε
    (delta_pos hα).le (by positivity) hP hPu (four_div_le_of_ceil_le hPl),
    hX.le_card_sub_card regularityReduced_le hfree,
    six_mul_epsilon_add_four_mul_delta_mul_sq_le hΔ hα hN]

lemma nonempty_hom_reducedGraph_of_deleteFar [DecidableEq V] (hΔ : 1 ≤ Δ) (hα : 0 < α)
    (hN : 2 ≤ Fintype.card V) {P : Finpartition (univ : Finset V)} (hP : P.IsEquipartition)
    (hPu : P.IsUniform X (epsilon Δ α)) (hPl : ⌈1 / epsilon Δ α⌉₊ ≤ #P.parts)
    (hX : X.DeleteFar (fun G ↦ K.Free G) (α * (Fintype.card V).choose 2)) :
    Nonempty (K →g X.reducedGraph P (epsilon Δ α) (delta α)) := by
  obtain ⟨g⟩ := not_not.1 (not_free_regularityReduced_of_deleteFar hΔ hα hN hP hPu hPl hX)
  exact ⟨(regularityReducedHom X P _ _).comp g.toHom⟩

end

section
variable {V W U : Type*} [Fintype V] {K : SimpleGraph W}
  {X : SimpleGraph V} {H : SimpleGraph U}
  {𝓕 : Set (SimpleGraph V)} {Δ n : ℕ} {α : ℝ}

lemma div_le_card_and_card_le_two_mul_div [DecidableEq V]
    {P : Finpartition (univ : Finset V)} (hP : P.IsEquipartition) {t : Finset V}
    (ht : t ∈ P.parts) :
    Fintype.card V / #P.parts ≤ #t ∧ #t ≤ 2 * (Fintype.card V / #P.parts) := by
  have := hP.card_part_le_average_add_one ht
  have := (Nat.one_le_div_iff (card_pos.2 ⟨_, ht⟩)).2 (P.card_parts_le_card.trans card_univ.le)
  exact ⟨by simpa using hP.average_le_card_part ht, by grind [card_univ]⟩

lemma div_pos_and_le_two_mul_mul_div [DecidableEq V] {P : Finpartition (univ : Finset V)}
    {M : ℕ} (hk : 0 < #P.parts) (hPM : #P.parts ≤ M) :
    0 < Fintype.card V / #P.parts ∧ Fintype.card V ≤ 2 * M * (Fintype.card V / #P.parts) := by
  have hkN : #P.parts ≤ Fintype.card V := P.card_parts_le_card.trans card_univ.le
  refine ⟨Nat.div_pos hkN hk, ?_⟩
  nlinarith [Nat.lt_mul_div_succ (Fintype.card V) hk, (Nat.one_le_div_iff hk).2 hkN]

end

section
variable {V W U : Type*} [Fintype V] [Fintype U] {K : SimpleGraph W}
  {X : SimpleGraph V} [DecidableRel X.Adj] {H : SimpleGraph U} [DecidableRel H.Adj]
  {𝓕 : Set (SimpleGraph V)} {Δ n : ℕ} {α : ℝ}

lemma exists_copy_forall_not_le_map_of_deleteFar (hΔ : 1 ≤ Δ) (hα : 0 < α)
    (h𝓕 : ∀ f c, 0 < f → 0 < c → {F ∈ 𝓕 | F.support.ncard = f ∧
      Nat.card (F.induce F.support).ConnectedComponent = c}.ncard ≤ n ^ (f - c + 1))
    (hbot : ⊥ ∉ 𝓕) (hHn : Fintype.card U ≤ n) (hHΔ : ∀ x, H.degree x ≤ Δ) (φ : H →g K)
    (hXn : C Δ α * n ≤ Fintype.card V)
    (hX : X.DeleteFar (fun G ↦ K.Free G) (α * (Fintype.card V).choose 2)) :
    ∃ f : H.Copy X, ∀ F ∈ 𝓕, ¬ F ≤ H.map f := by
  classical
  obtain hU | hU := isEmpty_or_nonempty U
  · exact exists_copy_forall_not_le_map_of_isEmpty hbot
  have hMN := two_mul_M_le_of_C_mul_le hΔ hα (Fintype.card_pos.trans_le hHn) hXn
  obtain ⟨P, hP, hlP, hPM, hPu⟩ := szemeredi_regularity X (epsilon_pos hΔ hα)
    ((SzemerediRegularity.le_bound _ _).trans (by grind : M Δ α ≤ Fintype.card V))
  obtain ⟨ρ⟩ :=
    nonempty_hom_reducedGraph_of_deleteFar hΔ hα (by grind [M_pos Δ α]) hP hPu hlP hX
  obtain ⟨hs, hNs⟩ := div_pos_and_le_two_mul_mul_div
    ((Nat.ceil_pos.2 (one_div_pos.2 (epsilon_pos hΔ hα))).trans_le hlP) hPM
  have hn := le_epsilon_mul_of_C_mul_le hΔ hα hXn hNs
  refine exists_copy_forall_not_le_map_of_isUniform (A := Subtype.val) (δ := delta α)
    (s := (Fintype.card V / #P.parts : ℕ)) ?_ hbot hHΔ (ρ.comp φ) ?_ ?_ ?_ ?_ hΔ
    (delta_pos hα) ((delta_le α).trans (by norm_num)) (Nat.cast_pos.2 hs)
  · intro f c hf hc
    grw [h𝓕 f c hf hc, Nat.cast_pow, hn]
    rfl
  · intro i
    grw [card_le_univ, hHn, hn, epsilon_le_one_sub_delta hΔ hα]
  · rintro ⟨t, ht⟩
    exact_mod_cast div_le_card_and_card_le_two_mul_div hP ht
  · intro i j hij
    exact P.disjoint i.property j.property (Subtype.coe_ne_coe.2 hij)
  · rintro i j ⟨-, huni, hden⟩
    exact ⟨huni, hden⟩

end

end SimpleGraph
end

/- Make each possible host edge a vertex of a hypergraph. The sets of
   edges of copies of H are its hyperedges. A small-weight cover gives
   a forbidden family to which the preceding embedding argument applies. -/

-- BddDegreeSizeRamseyViaContainers.SimpleGraph.CopyHypergraph
section

open Hypergraph

namespace SimpleGraph

variable {U V : Type*} {H : SimpleGraph U}

lemma edgeSet_fromEdgeSet_eq_of_subset {G : SimpleGraph V} {s : Set (Sym2 V)}
    (hs : s ⊆ G.edgeSet) : (fromEdgeSet s).edgeSet = s := by
  rw [edgeSet_fromEdgeSet, sdiff_eq_left]
  exact Set.disjoint_left.mpr (hs.trans G.edgeSet_subset_compl_diagSet)

def copyHypergraph (H : SimpleGraph U) (V : Type*) : Hypergraph (Sym2 V) where
  vertexSet := (⊤ : SimpleGraph V).edgeSet
  edgeSet := Set.range fun f : U ↪ V ↦ (H.map f).edgeSet
  subset_vertexSet_of_mem_edgeSet' := by
    rintro _ ⟨f, rfl⟩
    exact edgeSet_subset_edgeSet.2 le_top

@[simp]
lemma vertexSet_copyHypergraph :
    V(copyHypergraph H V) = (⊤ : SimpleGraph V).edgeSet := rfl

lemma ncard_vertexSet_copyHypergraph [Fintype V] :
    V(copyHypergraph H V).ncard = (Fintype.card V).choose 2 := by
  classical
  rw [vertexSet_copyHypergraph, ← coe_edgeFinset, Set.ncard_coe_finset,
    card_edgeFinset_top_eq_card_choose_two]

lemma isIndep_copyHypergraph_iff {G : SimpleGraph V} :
    (copyHypergraph H V).IsIndep G.edgeSet ↔ H.Free G := by
  rw [← not_iff_not, not_not, isContained_iff_exists_le_comap]
  simp [IsIndep, copyHypergraph, map_le_iff_le_comap]

lemma mem_edgeSet_induce_copyHypergraph {X : SimpleGraph V} (f : H.Copy X) :
    (H.map f).edgeSet ∈ E((copyHypergraph H V).induce X.edgeSet) :=
  ⟨⟨f.toEmbedding, rfl⟩, edgeSet_subset_edgeSet.2 ((map_le_iff_le_comap f.toEmbedding H X).mpr f.toHom.le_comap)⟩

end SimpleGraph
end

-- BddDegreeSizeRamseyViaContainers.Supersaturation.Weight
section

open Finset Hypergraph

namespace BddDegreeSizeRamseyViaContainers.Supersaturation

noncomputable def deltaWeight (Δ : ℕ) (α : ℝ) : ℝ := 1 / CWeight Δ α ^ 2

lemma two_le_CWeight (Δ : ℕ) (α : ℝ) : 2 ≤ CWeight Δ α := by
  unfold CWeight
  linarith [le_max_left 1 (C Δ α)]

lemma deltaWeight_pos (Δ : ℕ) (α : ℝ) : 0 < deltaWeight Δ α := by
  have := two_le_CWeight Δ α
  unfold deltaWeight
  positivity

lemma deltaWeight_lt (Δ : ℕ) (α : ℝ) : deltaWeight Δ α < 1 / 2 := by
  have := two_le_CWeight Δ α
  unfold deltaWeight
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

variable {Δ : ℕ} {α : ℝ}

lemma deltaWeight_mul_mul_sq (Δ : ℕ) (α q N : ℝ) :
    deltaWeight Δ α * q * N ^ 2 = q / (CWeight Δ α / N) ^ 2 := by
  rw [deltaWeight, div_pow, div_div_eq_mul_div]
  ring

lemma max_one_C_mul_le {n N : ℕ} (hN : CWeight Δ α * n ≤ N) :
    max 1 (C Δ α) * n ≤ N := by
  grw [← hN, CWeight]
  nlinarith [le_max_left 1 (C Δ α), (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

lemma pos_of_CWeight_mul_le {n N : ℕ} (hn : 0 < n) (hN : CWeight Δ α * n ≤ N) : 0 < N := by
  have := two_le_CWeight Δ α
  exact_mod_cast (by positivity : (0 : ℝ) < CWeight Δ α * n).trans_le hN

lemma le_floor_div_of_CWeight_mul_le {n N : ℕ} (hN : CWeight Δ α * n ≤ N) :
    n ≤ ⌊N / max 1 (C Δ α)⌋₊ :=
  Nat.le_floor ((le_div_iff₀ (by positivity)).2 (by linarith [max_one_C_mul_le hN]))

lemma C_mul_floor_div_le (N : ℕ) : C Δ α * ⌊N / max 1 (C Δ α)⌋₊ ≤ N := by
  grw [le_max_right 1 (C Δ α), Nat.floor_le (by positivity), mul_div_cancel₀ _ (by positivity)]

lemma div_two_mul_le_floor {c N : ℝ} (hc : 0 < c) (hcN : c ≤ N) :
    N / (2 * c) ≤ ⌊N / c⌋₊ := by
  have : (1 : ℝ) ≤ ⌊N / c⌋₊ := by
    exact_mod_cast (Nat.one_le_floor_iff _).2 ((one_le_div hc).2 hcN)
  rw [mul_comm, ← div_div]
  linarith [Nat.lt_floor_add_one (N / c)]

lemma div_CWeight_le_floor {n N : ℕ} (hn : 0 < n) (hN : CWeight Δ α * n ≤ N) :
    N / CWeight Δ α ≤ ⌊N / max 1 (C Δ α)⌋₊ := by
  rw [CWeight]
  apply div_two_mul_le_floor (by positivity)
  nlinarith [max_one_C_mul_le hN, le_max_left 1 (C Δ α), (Nat.one_le_cast.2 hn : (1 : ℝ) ≤ n)]

end BddDegreeSizeRamseyViaContainers.Supersaturation

namespace SimpleGraph

open BddDegreeSizeRamseyViaContainers.Supersaturation

variable {U V W : Type*} {θ : ℝ}

lemma card_filter_sym2_comap (G : SimpleGraph V) [DecidableRel G.Adj] (e : W ↪ V)
    (s : Finset W) :
    #(s.sym2.filter (· ∈ (G.comap e).edgeSet)) = #((s.map e).sym2.filter (· ∈ G.edgeSet)) := by
  rw [sym2_map, filter_map, card_map]
  congr 1
  apply filter_congr
  intro z _
  induction z with | h a b
  simp

lemma card_filter_sym2_le_choose_two (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Finset V) : #(s.sym2.filter (· ∈ G.edgeSet)) ≤ (#s).choose 2 := by
  classical
  rw [← Sym2.card_image_offDiag]
  apply card_le_card
  intro z hz
  induction z with | h a b
  obtain ⟨hab, hadj⟩ := mem_filter.1 hz
  obtain ⟨ha, hb⟩ := mk_mem_sym2_iff.1 hab
  exact mem_image.2 ⟨(a, b), mem_offDiag.2 ⟨ha, hb, G.ne_of_adj hadj⟩, rfl⟩

lemma card_filter_sym2_le_card_filter_sym2_preimage {H : SimpleGraph U}
    [DecidableRel H.Adj] {G : SimpleGraph V} [DecidableRel G.Adj] {f : U ↪ V} (hG : G ≤ H.map f)
    (s : Finset V) :
    #(s.sym2.filter (· ∈ G.edgeSet)) ≤
      #((s.preimage f f.injective.injOn).sym2.filter (· ∈ H.edgeSet)) := by
  rw [← card_map f.sym2Map]
  apply card_le_card
  intro z hz
  induction z with | h a b
  obtain ⟨hab, hadj⟩ := mem_filter.1 hz
  obtain ⟨ha, hb⟩ := mk_mem_sym2_iff.1 hab
  obtain ⟨a, b, hab', rfl, rfl⟩ := (map_adj _ _ _ _).1 (hG hadj)
  exact mem_map.2
    ⟨s(a, b), mem_filter.2 ⟨mk_mem_sym2_iff.2 ⟨mem_preimage.2 ha, mem_preimage.2 hb⟩, hab'⟩, rfl⟩

lemma card_filter_sym2_le_of_le_map {H : SimpleGraph U} [DecidableRel H.Adj] (hθ : 0 ≤ θ)
    (hHθ : ∀ s : Finset U, 3 ≤ s.card →
      (s.sym2.filter (· ∈ H.edgeSet)).card ≤ θ * (s.card - 2) + 1)
    {G : SimpleGraph V} [DecidableRel G.Adj] {f : U ↪ V} (hG : G ≤ H.map f) {s : Finset V}
    (hs : 2 ≤ #s) : #(s.sym2.filter (· ∈ G.edgeSet)) ≤ θ * (#s - 2) + 1 := by
  classical
  grw [card_filter_sym2_le_card_filter_sym2_preimage hG]
  obtain ht | ht := le_or_gt 3 #(s.preimage f f.injective.injOn)
  · grw [hHθ _ ht, (card_preimage _ _ _).trans_le (card_filter_le _ _)]
  grw [card_filter_sym2_le_choose_two, Nat.choose_le_choose 2 (by grind : _ ≤ 2)]
  norm_num
  nlinarith [(Nat.ofNat_le_cast.2 hs : (2 : ℝ) ≤ #s)]

lemma two_le_ncard_supp [Finite V] {G : SimpleGraph V} (hG : ∀ v, ∃ w, G.Adj v w)
    (c : G.ConnectedComponent) : 2 ≤ c.supp.ncard := by
  induction c using ConnectedComponent.ind with | h v
  obtain ⟨w, hw⟩ := hG v
  exact (Set.one_lt_ncard_iff (Set.toFinite _)).2
    ⟨v, w, rfl, ConnectedComponent.eq.2 hw.reachable.symm, hw.ne⟩

open Classical in

lemma card_edgeFinset_le_sum_card_filter_sym2 [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    #G.edgeFinset ≤ ∑ c : G.ConnectedComponent, #(c.supp.toFinset.sym2.filter (· ∈ G.edgeSet)) := by
  grw [← card_biUnion_le]
  apply card_le_card
  intro z hz
  induction z with | h a b
  have hadj := mem_edgeFinset.1 hz
  exact mem_biUnion.2 ⟨G.connectedComponentMk a, mem_univ _, mem_filter.2
    ⟨mk_mem_sym2_iff.2 ⟨by simp, by simpa using ConnectedComponent.eq.2 hadj.reachable.symm⟩,
      hadj⟩⟩

open Classical in
lemma sum_connectedComponent_ncard_supp [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ c : G.ConnectedComponent, c.supp.ncard = Nat.card V := by
  classical
  rw [Nat.card_eq_fintype_card]
  conv_rhs =>
    rw [← (set_fintype_card_eq_univ_iff _).mpr G.iUnion_connectedComponentSupp,
      ← Set.toFinset_card, Set.toFinset_iUnion ConnectedComponent.supp,
      Finset.card_biUnion (fun x _ y _ hxy ↦ Set.disjoint_toFinset.mpr
        (pairwise_disjoint_supp_connectedComponent _ hxy))]
  simp only [Set.ncard_eq_toFinset_card']

lemma card_edgeFinset_le_of_forall_card_filter_sym2_le [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : ∀ v, ∃ w, G.Adj v w)
    (hθ : ∀ s : Finset V, 2 ≤ #s → #(s.sym2.filter (· ∈ G.edgeSet)) ≤ θ * (#s - 2) + 1) :
    #G.edgeFinset ≤ Nat.card G.ConnectedComponent +
      θ * (Nat.card V - 2 * Nat.card G.ConnectedComponent) := by
  classical
  calc (#G.edgeFinset : ℝ)
      ≤ ∑ c : G.ConnectedComponent, (#(c.supp.toFinset.sym2.filter (· ∈ G.edgeSet)) : ℝ) := by
        exact_mod_cast card_edgeFinset_le_sum_card_filter_sym2 G
    _ ≤ ∑ c : G.ConnectedComponent, (θ * (c.supp.ncard - 2) + 1) := by
        apply sum_le_sum
        intro c _
        rw [Set.ncard_eq_toFinset_card']
        exact hθ _ ((two_le_ncard_supp hG c).trans_eq (Set.ncard_eq_toFinset_card' _))
    _ = _ := by
        rw [← G.sum_connectedComponent_ncard_supp, Nat.card_eq_fintype_card]
        simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, card_univ,
          nsmul_eq_mul]
        push_cast
        ring

lemma exists_adj_induce_support (G : SimpleGraph V) (v : G.support) :
    ∃ w, (G.induce G.support).Adj v w := by
  obtain ⟨w, hw⟩ := v.property
  exact ⟨⟨w, hw.right_mem_support⟩, hw⟩

lemma ncard_edgeSet_induce_support (G : SimpleGraph V) :
    (G.induce G.support).edgeSet.ncard = G.edgeSet.ncard := by
  conv_rhs => rw [← spanningCoe_induce_support (G := G)]
  rw [spanningCoe, edgeSet_map,
    Set.ncard_image_of_injective _ (Function.Embedding.sym2Map _).injective]

lemma two_mul_card_connectedComponent_induce_support_le [Finite V] (G : SimpleGraph V) :
    2 * Nat.card (G.induce G.support).ConnectedComponent ≤ G.support.ncard := by
  rw [← Nat.card_coe_set_eq]
  exact two_mul_card_connectedComponent_le_card (exists_adj_induce_support G)

lemma ncard_edgeSet_le_of_le_map [Finite V] {H : SimpleGraph U} [DecidableRel H.Adj]
    (hθ : 0 ≤ θ)
    (hHθ : ∀ s : Finset U, 3 ≤ s.card →
      (s.sym2.filter (· ∈ H.edgeSet)).card ≤ θ * (s.card - 2) + 1)
    {G : SimpleGraph V} {f : U ↪ V} (hG : G ≤ H.map f) :
    G.edgeSet.ncard ≤ Nat.card (G.induce G.support).ConnectedComponent +
      θ * (G.support.ncard - 2 * Nat.card (G.induce G.support).ConnectedComponent) := by
  classical
  have := Fintype.ofFinite V
  rw [← ncard_edgeSet_induce_support, ← coe_edgeFinset, Set.ncard_coe_finset,
    ← Nat.card_coe_set_eq]
  refine card_edgeFinset_le_of_forall_card_filter_sym2_le (exists_adj_induce_support G) ?_
  intro s hs
  rw [card_filter_sym2_comap]
  simpa using card_filter_sym2_le_of_le_map hθ hHθ hG
    (s := s.map (Function.Embedding.subtype _)) (by simpa using hs)

lemma setOf_eq_empty_of_lt_two_mul [Finite V] (𝓕 : Set (SimpleGraph V)) {y κ : ℕ}
    (h : y < 2 * κ) :
    {G ∈ 𝓕 | G.support.ncard = y ∧ Nat.card (G.induce G.support).ConnectedComponent = κ} = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro G ⟨-, rfl, rfl⟩
  exact h.not_ge (two_mul_card_connectedComponent_induce_support_le G)

lemma pow_mul_pow_le_pow {q x : ℝ} {m κ y : ℕ} (hq₀ : 0 < q) (hq₁ : q ≤ 1) (hx : 0 ≤ x)
    (hxq : x ≤ q ^ θ) (hy : 2 * κ ≤ y) (hm : m ≤ κ + θ * (y - 2 * κ)) :
    q ^ κ * x ^ (y - 2 * κ) ≤ q ^ m := by
  calc q ^ κ * x ^ (y - 2 * κ) ≤ q ^ (κ : ℝ) * (q ^ θ) ^ ((y - 2 * κ : ℕ) : ℝ) := by
        rw [Real.rpow_natCast, Real.rpow_natCast]
        gcongr
    _ = q ^ ((κ : ℝ) + θ * ((y - 2 * κ : ℕ) : ℝ)) := by
        rw [← Real.rpow_mul hq₀.le, Real.rpow_add hq₀]
    _ ≤ q ^ (m : ℝ) := by
        apply Real.rpow_le_rpow_of_exponent_ge hq₀ hq₁
        push_cast [hy]
        linarith
    _ = q ^ m := Real.rpow_natCast q m

lemma le_one_div_pow_of_mul_le {q x k : ℝ} {κ y : ℕ} (hx : 0 < x) (hxq : x ≤ q)
    (hk : 0 ≤ k) (hκ : 1 ≤ κ) (hy : 2 * κ ≤ y) (h : k * (q ^ κ * x ^ (y - 2 * κ)) ≤ q / x ^ 2) :
    k ≤ (1 / x) ^ (y - κ + 1) := by
  have hq : 0 < q := hx.trans_le hxq
  rw [div_pow, one_pow, le_div_iff₀ (by positivity),
    (by grind : y - κ + 1 = y - 2 * κ + (κ - 1) + 2), pow_add, pow_add]
  rw [le_div_iff₀ (by positivity), ← pow_sub_one_mul (by grind : κ ≠ 0)] at h
  calc k * (x ^ (y - 2 * κ) * x ^ (κ - 1) * x ^ 2)
      ≤ k * (x ^ (y - 2 * κ) * q ^ (κ - 1) * x ^ 2) := by gcongr
    _ ≤ 1 := by
      refine le_of_mul_le_mul_right ?_ hq
      linarith [(by ring : k * (x ^ (y - 2 * κ) * q ^ (κ - 1) * x ^ 2) * q =
        k * (q ^ (κ - 1) * q * x ^ (y - 2 * κ)) * x ^ 2)]

lemma ncard_mul_le_weight [Finite V] {𝒢 : Hypergraph (Sym2 V)} {T : Set (SimpleGraph V)}
    {q b : ℝ} (hq : 0 ≤ q) (hT : ∀ G ∈ T, G.edgeSet ∈ E(𝒢))
    (hb : ∀ G ∈ T, b ≤ q ^ G.edgeSet.ncard) : T.ncard * b ≤ 𝒢.weight q := by
  have hE : E(𝒢).Finite := Set.toFinite _
  have hT' : (edgeSet '' T).Finite := Set.toFinite _
  rw [← Set.ncard_image_of_injective T edgeSet_injective, weight,
    finsum_mem_eq_finite_toFinset_sum _ hE, Set.ncard_eq_toFinset_card _ hT', ← nsmul_eq_mul]
  grw [card_nsmul_le_sum _ (fun e : Set (Sym2 V) ↦ q ^ e.ncard) b ?_]
  · refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ by positivity
    intro e he
    obtain ⟨G, hG, rfl⟩ := hT'.mem_toFinset.1 he
    exact hE.mem_toFinset.2 (hT G hG)
  intro e he
  obtain ⟨G, hG, rfl⟩ := hT'.mem_toFinset.1 he
  exact hb G hG

def coverGraphs (H : SimpleGraph U) (𝒢 : Hypergraph (Sym2 V)) : Set (SimpleGraph V) :=
  {G | G.edgeSet ∈ E(𝒢) ∧ ∃ f : U ↪ V, G ≤ H.map f}

lemma bot_notMem_coverGraphs {H : SimpleGraph U} {𝒢 : Hypergraph (Sym2 V)}
    (h𝒢 : ∀ e ∈ E(𝒢), e.Nonempty) : ⊥ ∉ coverGraphs H 𝒢 := by
  rintro ⟨h, -⟩
  simpa using h𝒢 _ h

lemma exists_mem_coverGraphs_le_map {H : SimpleGraph U} {𝒢 : Hypergraph (Sym2 V)}
    {X : SimpleGraph V} (hcov : 𝒢.Covers ((copyHypergraph H V).induce X.edgeSet))
    (f : H.Copy X) : ∃ G ∈ coverGraphs H 𝒢, G ≤ H.map f := by
  obtain ⟨Y, hY, hYf⟩ := hcov _ (mem_edgeSet_induce_copyHypergraph f)
  have hYe := edgeSet_fromEdgeSet_eq_of_subset hYf
  have hle : fromEdgeSet Y ≤ H.map f := by rwa [← edgeSet_subset_edgeSet, hYe]
  exact ⟨fromEdgeSet Y, ⟨by rwa [hYe], f.toEmbedding, hle⟩, hle⟩

lemma ncard_mul_le_weight_coverGraphs [Finite V] {H : SimpleGraph U} [DecidableRel H.Adj]
    (hθ : 0 ≤ θ)
    (hHθ : ∀ s : Finset U, 3 ≤ s.card →
      (s.sym2.filter (· ∈ H.edgeSet)).card ≤ θ * (s.card - 2) + 1)
    {q x : ℝ} (hq₀ : 0 < q) (hq₁ : q ≤ 1) (hx : 0 ≤ x) (hxq : x ≤ q ^ θ)
    (𝒢 : Hypergraph (Sym2 V)) (y κ : ℕ) :
    {G ∈ coverGraphs H 𝒢 | G.support.ncard = y ∧
      Nat.card (G.induce G.support).ConnectedComponent = κ}.ncard * (q ^ κ * x ^ (y - 2 * κ)) ≤
      𝒢.weight q := by
  apply ncard_mul_le_weight hq₀.le
  · rintro G ⟨⟨hG, -⟩, -⟩
    exact hG
  · rintro G ⟨⟨-, f, hGf⟩, rfl, rfl⟩
    exact pow_mul_pow_le_pow hq₀ hq₁ hx hxq (two_mul_card_connectedComponent_induce_support_le G)
      (ncard_edgeSet_le_of_le_map hθ hHθ hGf)

variable [Fintype U] [Fintype V] {Δ : ℕ} {α q : ℝ} {H : SimpleGraph U} [DecidableRel H.Adj]

lemma ncard_setOf_le_floor_pow [Nonempty U] (hθ : 1 ≤ θ)
    (hHθ : ∀ s : Finset U, 3 ≤ s.card →
      (s.sym2.filter (· ∈ H.edgeSet)).card ≤ θ * (s.card - 2) + 1)
    (hN : CWeight Δ α * Fintype.card U ≤ Fintype.card V) (hq₀ : 0 < q) (hq₁ : q ≤ 1)
    (hq : CWeight Δ α / Fintype.card V ≤ q ^ θ) {𝒢 : Hypergraph (Sym2 V)}
    (hw : 𝒢.weight q ≤ deltaWeight Δ α * q * Fintype.card V ^ 2) {y κ : ℕ} (hκ : 0 < κ) :
    {G ∈ coverGraphs H 𝒢 | G.support.ncard = y ∧
      Nat.card (G.induce G.support).ConnectedComponent = κ}.ncard ≤
      ⌊Fintype.card V / max 1 (C Δ α)⌋₊ ^ (y - κ + 1) := by
  obtain hy | hy := lt_or_ge y (2 * κ)
  · simp [setOf_eq_empty_of_lt_two_mul _ hy]
  have := two_le_CWeight Δ α
  have hx : 0 < CWeight Δ α / Fintype.card V :=
    div_pos (by positivity) (Nat.cast_pos.2 (pos_of_CWeight_mul_le Fintype.card_pos hN))
  have hT := ncard_mul_le_weight_coverGraphs (H := H) (by linarith) hHθ hq₀ hq₁ hx.le hq 𝒢 y κ
  grw [hw, deltaWeight_mul_mul_sq] at hT
  grw [← Nat.cast_le (α := ℝ), le_one_div_pow_of_mul_le hx
    (hq.trans (Real.rpow_le_self_of_le_one hq₀.le hq₁ hθ)) (Nat.cast_nonneg _) hκ hy hT,
    one_div_div, Nat.cast_pow]
  gcongr
  exact div_CWeight_le_floor Fintype.card_pos hN

lemma not_deleteFar_of_covers_copyHypergraph [Nonempty U] (hΔ : 1 ≤ Δ) (hα : 0 < α)
    (hθ : 1 ≤ θ) {F : SimpleGraph W} (hH : ∀ x, H.degree x ≤ Δ) (φ : H →g F)
    (hHθ : ∀ s : Finset U, 3 ≤ s.card →
      (s.sym2.filter (· ∈ H.edgeSet)).card ≤ θ * (s.card - 2) + 1)
    (hN : CWeight Δ α * Fintype.card U ≤ Fintype.card V) (hq₀ : 0 < q) (hq₁ : q ≤ 1)
    (hq : CWeight Δ α / Fintype.card V ≤ q ^ θ) {X : SimpleGraph V} [DecidableRel X.Adj]
    {𝒢 : Hypergraph (Sym2 V)} (h𝒢 : ∀ e ∈ E(𝒢), e.Nonempty)
    (hcov : 𝒢.Covers ((copyHypergraph H V).induce X.edgeSet))
    (hw : 𝒢.weight q ≤ deltaWeight Δ α * q * Fintype.card V ^ 2) :
    ¬ X.DeleteFar (fun G ↦ F.Free G) (α * (Fintype.card V).choose 2) := by
  intro hX
  obtain ⟨f, hf⟩ := exists_copy_forall_not_le_map_of_deleteFar
    (n := ⌊Fintype.card V / max 1 (C Δ α)⌋₊) (𝓕 := coverGraphs H 𝒢) hΔ hα
    (fun _ _ _ hκ ↦ ncard_setOf_le_floor_pow hθ hHθ hN hq₀ hq₁ hq hw hκ)
    (bot_notMem_coverGraphs h𝒢) (le_floor_div_of_CWeight_mul_le hN) hH φ (C_mul_floor_div_le _) hX
  obtain ⟨G, hG, hGf⟩ := exists_mem_coverGraphs_le_map hcov f
  exact hf G hG hGf

end SimpleGraph
end

/- Cubic graph decomposition and finite affine lines. -/

namespace SimpleGraph

def IsCliqueDecomposition {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (𝒞 : Finset (Finset V)) : Prop :=
  (∀ Q ∈ 𝒞, G.IsNClique k Q) ∧
  ∀ ⦃x y : V⦄, G.Adj x y → ∃! Q, Q ∈ 𝒞 ∧ x ∈ Q ∧ y ∈ Q

lemma IsCliqueDecomposition.eq_of_mem_of_mem {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {𝒞 : Finset (Finset V)} (h : G.IsCliqueDecomposition k 𝒞) {A B : Finset V}
    (ha : A ∈ 𝒞) (hb : B ∈ 𝒞) {x y : V} (hne : x ≠ y)
    (hax : x ∈ A) (hay : y ∈ A) (hbx : x ∈ B) (hby : y ∈ B) : A = B :=
  (h.2 ((h.1 A ha).isClique hax hay hne)).unique ⟨ha, hax, hay⟩ ⟨hb, hbx, hby⟩

open Finset in
theorem exists_affine_blocks (k L : ℕ) (hk : k.Prime) (hL : 1 ≤ L) :
    ∃ N, L ≤ N ∧ N ≤ k * L ∧ ∃ 𝒞 : Finset (Finset (Fin N)),
      (⊤ : SimpleGraph (Fin N)).IsCliqueDecomposition k 𝒞 := by
  classical
  let _ : Fact k.Prime := ⟨hk⟩
  let d := (Nat.log k L).succ
  let N := k ^ d
  refine ⟨N, (Nat.lt_pow_succ_log_self hk.one_lt L).le, ?_, ?_⟩
  · dsimp [N, d]
    rw [pow_succ']
    exact Nat.mul_le_mul_left k (Nat.pow_log_le_self k (by omega))
  let f : Fin N ≃ (Fin d → ZMod k) := Fintype.equivOfCardEq
    (by rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, ZMod.card])
  let B (x y : Fin N) : Finset (Fin N) :=
    univ.image fun t : ZMod k ↦ f.symm (AffineMap.lineMap (f x) (f y) t)
  have hB (x y z : Fin N) :
      z ∈ B x y ↔ f z ∈ line[ZMod k, f x, f y] := by
    simp [B, mem_affineSpan_pair_iff_exists_lineMap_eq, Equiv.symm_apply_eq]
  refine ⟨univ.offDiag.image (fun p : Fin N × Fin N ↦ B p.1 p.2), ?_, ?_⟩
  · intro Q hQ
    obtain ⟨⟨x, y⟩, hp, rfl⟩ := mem_image.mp hQ
    have hxy : x ≠ y := (mem_offDiag.mp hp).2.2
    refine ⟨fun _ _ _ _ hne ↦ hne, ?_⟩
    change (B x y).card = k
    exact (card_image_of_injective _
      (f.symm.injective.comp (AffineMap.lineMap_injective (ZMod k)
        (f.injective.ne hxy)))).trans (card_univ.trans (ZMod.card k))
  · intro x y hxy
    refine ⟨B x y, ⟨mem_image.mpr ⟨(x, y), mem_offDiag.mpr
        ⟨mem_univ x, mem_univ y, hxy.ne⟩, rfl⟩,
      (hB _ _ _).mpr (left_mem_affineSpan_pair _ _ _),
      (hB _ _ _).mpr (right_mem_affineSpan_pair _ _ _)⟩, ?_⟩
    rintro Q ⟨hQ, hx, hy⟩
    obtain ⟨⟨a, b⟩, -, rfl⟩ := mem_image.mp hQ
    have he := affineSpan_pair_eq_of_mem_of_mem_of_ne ((hB a b x).mp hx)
      ((hB a b y).mp hy) (f.injective.ne hxy.ne)
    change B a b = B x y
    ext z
    rw [hB, hB, he]

end SimpleGraph

/- Separate small regular components. The rest satisfies the required
   edge bound on every vertex subset. To handle the small components,
   either pack them disjointly or delete a small number of vertices
   and obtain a graph with no large clique. -/

-- BddDegreeSizeRamseyViaContainers.SimpleGraph.Decomposition
section

open Finset

namespace SimpleGraph

variable {α V : Type*}

noncomputable def smallRegularPart [Fintype α] (H : SimpleGraph α) [DecidableRel H.Adj] (Δ k : ℕ) :
    Finset α := by
  classical
  exact {v | (∀ w, H.Reachable v w → H.degree w = Δ) ∧ #{w | H.Reachable v w} ≤ k + 1}

def restrict (G : SimpleGraph V) (U : Set V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ∈ U ∧ y ∈ U
  symm := ⟨fun _ _ ⟨h, hx, hy⟩ ↦ ⟨h.symm, hy, hx⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h.ne rfl⟩

@[simp]
lemma restrict_adj {G : SimpleGraph V} {U : Set V} {x y : V} :
    (G.restrict U).Adj x y ↔ G.Adj x y ∧ x ∈ U ∧ y ∈ U :=
  Iff.rfl

lemma mem_of_mem_isNClique_restrict {G : SimpleGraph V} {U : Set V} {K : Finset V}
    {n : ℕ} (hn : 2 ≤ n) (hK : (G.restrict U).IsNClique n K) {z : V} (hz : z ∈ K) : z ∈ U := by
  obtain ⟨z', hz', hne⟩ := exists_mem_ne (hK.card_eq ▸ hn) z
  obtain ⟨-, h, -⟩ := hK.isClique hz hz' hne.symm
  exact h

variable {H : SimpleGraph α} {Δ k : ℕ}

lemma mem_smallRegularPart [Fintype α] [DecidableRel H.Adj] {x : α} :
    x ∈ H.smallRegularPart Δ k ↔
      (∀ w, H.Reachable x w → H.degree w = Δ) ∧ ∃ C : Finset α,
        (∀ w, H.Reachable x w ↔ w ∈ C) ∧ #C ≤ k + 1 := by
  classical
  simp only [smallRegularPart, mem_filter, mem_univ, true_and]
  apply and_congr_right
  intro
  refine ⟨fun h ↦ ⟨_, fun w ↦ by simp, h⟩, ?_⟩
  rintro ⟨C, hC, hCk⟩
  simpa [hC] using hCk

lemma mem_of_reachable {t : Finset α} (ht : ∀ x ∈ t, ∀ y, H.Adj x y → y ∈ t)
    {x y : α} (hx : x ∈ t) (hxy : H.Reachable x y) : y ∈ t := by
  obtain ⟨p⟩ := hxy
  induction p with
  | nil => exact hx
  | cons h _ ih => exact ih (ht _ hx _ h)

lemma mem_smallRegularPart_of_adj [Fintype α] [DecidableRel H.Adj] {x y : α} (hy : y ∈ H.smallRegularPart Δ k)
    (hxy : H.Adj x y) : x ∈ H.smallRegularPart Δ k := by
  have h (w : α) : H.Reachable x w ↔ H.Reachable y w :=
    ⟨hxy.symm.reachable.trans, hxy.reachable.trans⟩
  simpa [mem_smallRegularPart, h] using hy

lemma exists_cliqueFree_restrict_of_injOn [Fintype α] [DecidableRel H.Adj] [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (hk : 1 ≤ k) (hHG : H.Free G) (S : Finset α) (hS : ∀ x ∈ S, ∀ y, H.Adj x y → y ∈ S)
    (hSR : ∀ x ∉ S, x ∈ H.smallRegularPart Δ k) (φ : α → V) (hφ : Set.InjOn φ S)
    (hφG : ∀ x ∈ S, ∀ y ∈ S, H.Adj x y → G.Adj (φ x) (φ y)) :
    ∃ U : Finset V, Fintype.card V ≤ #U + Fintype.card α ∧
      (G.restrict U).CliqueFree (k + 1) := by
  classical
  by_cases hU : (G.restrict ↑(S.image φ)ᶜ).CliqueFree (k + 1)
  · refine ⟨(S.image φ)ᶜ, ?_, hU⟩
    grind [card_compl, card_image_le (s := S) (f := φ), card_le_univ S,
      card_le_univ (S.image φ)]
  obtain ⟨x, hx⟩ : ∃ x, x ∉ S := by
    by_contra! h
    exact hHG ⟨⟨⟨φ, hφG _ (h _) _ (h _)⟩, fun a b hab ↦ hφ (h a) (h b) hab⟩⟩
  obtain ⟨K, hK⟩ := not_forall_not.1 hU
  have hKU (z : V) (hz : z ∈ K) : z ∉ S.image φ := by
    simpa using mem_of_mem_isNClique_restrict (by grind) hK hz
  obtain ⟨-, C, hC, hCk⟩ := mem_smallRegularPart.1 (hSR x hx)
  obtain ⟨f, hfK, hf⟩ := C.finite_toSet.exists_injOn_of_encard_le (t := (K : Set V))
    (by simpa [hK.card_eq] using (Nat.cast_le (α := ℕ∞)).2 hCk)
  have hCS (w : α) (hw : w ∈ C) : w ∉ S := fun hwS ↦
    hx (mem_of_reachable hS hwS ((hC w).2 hw).symm)
  refine exists_cliqueFree_restrict_of_injOn hk hHG (S ∪ C) ?_ (fun y hy ↦ hSR y (by grind))
    (C.piecewise f φ) ?_ ?_
  · intro a ha b hab
    grind [Adj.reachable, Reachable.trans]
  · intro a ha b hb hab
    grind [piecewise_eq_of_mem, piecewise_eq_of_notMem, mem_image_of_mem, Set.InjOn, Set.MapsTo]
  · intro a ha b hb hab
    rcases mem_union.1 ha with ha | ha
    · grind [piecewise_eq_of_notMem]
    · have hb : b ∈ C := (hC b).1 (((hC a).2 ha).trans hab.reachable)
      rw [piecewise_eq_of_mem _ _ _ ha, piecewise_eq_of_mem _ _ _ hb]
      obtain ⟨h, -⟩ := hK.isClique (hfK ha) (hfK hb) ((hf.ne_iff ha hb).2 hab.ne)
      exact h
termination_by Fintype.card α - #S
decreasing_by
  classical
  grind [card_le_univ (S ∪ C), card_lt_card ((ssubset_iff_of_subset subset_union_left).2
    ⟨x, mem_union_right _ ((hC x).1 .rfl), hx⟩)]

lemma free_induce_compl_or_exists_cliqueFree_restrict [Fintype α] [DecidableRel H.Adj] [Fintype V] {G : SimpleGraph V} (Δ k : ℕ)
    (hk : 1 ≤ k) (hHG : H.Free G) :
    (H.induce ((H.smallRegularPart Δ k)ᶜ : Set α)).Free G ∨
      ∃ U : Finset V, Fintype.card V ≤ #U + Fintype.card α ∧
        (G.restrict U).CliqueFree (k + 1) := by
  classical
  rw [or_iff_not_imp_left]
  intro hf
  obtain ⟨f⟩ := not_not.1 hf
  cases isEmpty_or_nonempty V
  · exact ⟨∅, by simp, cliqueFree_of_card_lt (by simp)⟩
  refine exists_cliqueFree_restrict_of_injOn (Δ := Δ) hk hHG (H.smallRegularPart Δ k)ᶜ ?_ (by simp)
    (fun x ↦ if hx : x ∈ H.smallRegularPart Δ k then Classical.arbitrary V else f ⟨x, hx⟩)
    ?_ ?_
  · intro x hx y hxy
    grind [mem_compl, mem_smallRegularPart_of_adj]
  · intro x hx y hy h
    simp only [coe_compl, Set.mem_compl_iff, mem_coe] at hx hy
    exact congrArg Subtype.val (f.injective (by simpa [hx, hy] using h))
  · intro x hx y hy hxy
    rw [mem_compl] at hx hy
    simp only [hx, hy, ↓reduceDIte]
    exact f.toHom.map_adj hxy

lemma card_filter_mem_edgeSet_eq_card_edgeFinset_induce [DecidableRel H.Adj] [Finite α] (t : Finset α) :
    #{e ∈ t.sym2 | e ∈ H.edgeSet} = #(H.induce (t : Set α)).edgeFinset := by
  classical
  have := Fintype.ofFinite α
  rw [← card_map (Function.Embedding.subtype (· ∈ (t : Set α))).sym2Map]
  convert congrArg card (map_edgeFinset_induce (G := H) (s := (t : Set α))).symm using 3 <;>
    ext <;> simp [and_comm]

lemma two_mul_card_filter_mem_edgeSet [Fintype α] [DecidableRel H.Adj] [DecidableEq α] (t : Finset α) :
    2 * #{e ∈ t.sym2 | e ∈ H.edgeSet} = ∑ x ∈ t, #(H.neighborFinset x ∩ t) := by
  rw [card_filter_mem_edgeSet_eq_card_edgeFinset_induce, ← sum_degrees_eq_twice_card_edges,
    sum_subtype t (p := (· ∈ (t : Set α))) fun _ ↦ Iff.rfl]
  congr with x
  rw [← card_neighborFinset_eq_degree, ← card_map (Function.Embedding.subtype _)]
  convert congrArg card (map_neighborFinset_induce (G := H) (s := (t : Set α)) x) using 3 <;>
    ext <;> simp

lemma card_neighborFinset_inter_le [Fintype α] [DecidableRel H.Adj] [DecidableEq α] (hH : ∀ x, H.degree x ≤ Δ) (x : α)
    (t : Finset α) : #(H.neighborFinset x ∩ t) ≤ Δ := by
  grw [card_le_card inter_subset_left, card_neighborFinset_eq_degree, hH]

lemma two_mul_card_filter_mem_edgeSet_add_card_le [DecidableRel H.Adj] [Finite α] (t : Finset α) :
    2 * #{e ∈ t.sym2 | e ∈ H.edgeSet} + #t ≤ #t * #t := by
  classical
  have := Fintype.ofFinite α
  rw [two_mul_card_filter_mem_edgeSet, card_eq_sum_ones t, ← sum_add_distrib, ← card_eq_sum_ones,
    ← smul_eq_mul]
  apply sum_le_card_nsmul
  intro x hx
  exact card_lt_card ((ssubset_iff_of_subset inter_subset_right).2 ⟨x, hx, by simp⟩)

lemma two_mul_card_filter_mem_edgeSet_le [Fintype α] [DecidableRel H.Adj] (hH : ∀ x, H.degree x ≤ Δ) (t : Finset α) :
    2 * #{e ∈ t.sym2 | e ∈ H.edgeSet} ≤ Δ * #t := by
  classical
  rw [two_mul_card_filter_mem_edgeSet, mul_comm, ← smul_eq_mul]
  apply sum_le_card_nsmul
  intro x _
  exact card_neighborFinset_inter_le hH x t

lemma subset_smallRegularPart_of_two_mul_card_filter_mem_edgeSet_eq [Fintype α] [DecidableRel H.Adj]
    (hH : ∀ x, H.degree x ≤ Δ) {t : Finset α} (ht : #t ≤ k + 1)
    (h : 2 * #{e ∈ t.sym2 | e ∈ H.edgeSet} = Δ * #t) : t ⊆ H.smallRegularPart Δ k := by
  classical
  rw [two_mul_card_filter_mem_edgeSet, mul_comm, ← smul_eq_mul, ← sum_const,
    sum_eq_sum_iff_of_le fun x _ ↦ card_neighborFinset_inter_le hH x t] at h
  have hN (x : α) (hx : x ∈ t) : H.neighborFinset x ⊆ t := inter_eq_left.1 <|
    eq_of_subset_of_card_le inter_subset_left (by grw [card_neighborFinset_eq_degree, hH, h x hx])
  have ht' (x : α) (hx : x ∈ t) (y : α) (hxy : H.Adj x y) : y ∈ t := hN x hx (by simpa)
  intro x hx
  rw [mem_smallRegularPart]
  refine ⟨?_, ({w | H.Reachable x w} : Finset α), by simp, ?_⟩
  · intro w hw
    have hwt := mem_of_reachable ht' hx hw
    simpa [inter_eq_left.2 (hN w hwt)] using h w hwt
  · grw [← ht]
    exact card_le_card fun w hw ↦ mem_of_reachable ht' hx (by simpa using hw)

lemma two_mul_card_filter_mem_edgeSet_lt [Fintype α] [DecidableRel H.Adj] (hH : ∀ x, H.degree x ≤ Δ) {t : Finset α}
    (ht : t.Nonempty) (htk : #t ≤ k + 1) (htR : Disjoint t (H.smallRegularPart Δ k)) :
    2 * #{e ∈ t.sym2 | e ∈ H.edgeSet} < Δ * #t := by
  refine (two_mul_card_filter_mem_edgeSet_le hH t).lt_of_ne ?_
  intro h
  obtain ⟨x, hx⟩ := ht
  exact Finset.disjoint_left.1 htR hx
    (subset_smallRegularPart_of_two_mul_card_filter_mem_edgeSet_eq hH htk h hx)

lemma card_filter_mem_edgeSet_induce [DecidableRel H.Adj] (B : Set α) (s : Finset B) :
    #{e ∈ s.sym2 | e ∈ (H.induce B).edgeSet} =
      #{e ∈ (s.map (Function.Embedding.subtype _)).sym2 | e ∈ H.edgeSet} := by
  rw [sym2_map, filter_map, card_map]
  congr 1
  apply filter_congr
  intro e _
  induction e using Sym2.ind
  simp

lemma disjoint_map_subtype {R : Finset α} (s : Finset ↥(R : Set α)ᶜ) :
    Disjoint (s.map (Function.Embedding.subtype _)) R := by
  simp +contextual [Finset.disjoint_left]

lemma le_mul_sub_two_add_one_of_two_le {e v : ℕ} (hΔ : 2 ≤ Δ) (hv : 3 ≤ v)
    (h₁ : 2 * e + v ≤ v * v) (h₂ : 2 * e ≤ Δ * v) (h₃ : v = Δ + 1 → 2 * e + 2 ≤ Δ * v) :
    e ≤ ((Δ + 2) / 2 - 1 / Δ : ℝ) * (v - 2) + 1 := by
  rify at hΔ hv
  have key : 2 * Δ * e ≤ (Δ ^ 2 + 2 * Δ - 2 : ℝ) * (v - 2) + 2 * Δ := by
    obtain hvΔ | rfl | hvΔ : v ≤ Δ ∨ v = Δ + 1 ∨ Δ + 2 ≤ v := by grind
    · rify at h₁ hvΔ
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Δ) (by linarith : (0 : ℝ) ≤ v * v - v - 2 * e),
        mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ v - 2) (by linarith : (0 : ℝ) ≤ Δ))
          (by linarith : (0 : ℝ) ≤ Δ - v),
        mul_nonneg (by linarith : (0 : ℝ) ≤ v - 2) (by linarith : (0 : ℝ) ≤ Δ - 2)]
    · have h₃' : (2 * e + 2 : ℝ) ≤ Δ * (Δ + 1) := by exact_mod_cast h₃ rfl
      push_cast
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Δ)
        (by linarith : (0 : ℝ) ≤ Δ * (Δ + 1) - 2 * e - 2)]
    · rify at h₂ hvΔ
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Δ) (by linarith : (0 : ℝ) ≤ Δ * v - 2 * e),
        mul_nonneg (by linarith : (0 : ℝ) ≤ Δ - 1) (by linarith : (0 : ℝ) ≤ v - Δ - 2)]
  rw [(by field_simp : ((Δ + 2) / 2 - 1 / Δ : ℝ) = (Δ ^ 2 + 2 * Δ - 2) / (2 * Δ)),
    div_mul_eq_mul_div, div_add_one (by positivity), le_div_iff₀ (by positivity)]
  linarith

lemma le_mul_sub_two_add_one_of_three_le {e v : ℕ} (hΔ : 3 ≤ Δ) (hv : 3 ≤ v)
    (h₁ : 2 * e + v ≤ v * v) (h₂ : 2 * e ≤ Δ * v) (h₃ : v = Δ + 1 → 2 * e + 2 ≤ Δ * v)
    (h₄ : v = Δ + 2 → 2 * e + 1 ≤ Δ * v) :
    e ≤ ((Δ ^ 2 + Δ - 4) / (2 * (Δ - 1)) : ℝ) * (v - 2) + 1 := by
  rify at hΔ hv
  have key : 2 * (Δ - 1) * e ≤ (Δ ^ 2 + Δ - 4 : ℝ) * (v - 2) + 2 * (Δ - 1) := by
    obtain hvΔ | rfl | rfl | hvΔ : v ≤ Δ ∨ v = Δ + 1 ∨ v = Δ + 2 ∨ Δ + 3 ≤ v := by grind
    · rify at h₁ hvΔ
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Δ - 1)
          (by linarith : (0 : ℝ) ≤ v * v - v - 2 * e),
        mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ v - 2) (by linarith : (0 : ℝ) ≤ Δ - 1))
          (by linarith : (0 : ℝ) ≤ Δ - v),
        mul_nonneg (by linarith : (0 : ℝ) ≤ v - 2) (by linarith : (0 : ℝ) ≤ Δ - 3)]
    · have h₃' : (2 * e + 2 : ℝ) ≤ Δ * (Δ + 1) := by exact_mod_cast h₃ rfl
      push_cast
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Δ - 1)
        (by linarith : (0 : ℝ) ≤ Δ * (Δ + 1) - 2 * e - 2)]
    · have h₄' : (2 * e + 1 : ℝ) ≤ Δ * (Δ + 2) := by exact_mod_cast h₄ rfl
      push_cast
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Δ - 1)
        (by linarith : (0 : ℝ) ≤ Δ * (Δ + 2) - 2 * e - 1)]
    · rify at h₂ hvΔ
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Δ - 1)
          (by linarith : (0 : ℝ) ≤ Δ * v - 2 * e),
        mul_nonneg (by linarith : (0 : ℝ) ≤ Δ - 2) (by linarith : (0 : ℝ) ≤ v - Δ - 3)]
  rw [div_mul_eq_mul_div, div_add_one (by nlinarith), le_div_iff₀ (by nlinarith)]
  linarith

lemma card_filter_mem_edgeSet_induce_compl_le [Fintype α] [DecidableRel H.Adj] (hΔ : 2 ≤ Δ) (hH : ∀ x, H.degree x ≤ Δ)
    (s : Finset ↥((H.smallRegularPart Δ Δ)ᶜ : Set α)) (hs : 3 ≤ #s) :
    #{e ∈ s.sym2 | e ∈ (H.induce ((H.smallRegularPart Δ Δ)ᶜ : Set α)).edgeSet} ≤
      ((Δ + 2) / 2 - 1 / Δ : ℝ) * (#s - 2) + 1 := by
  rw [card_filter_mem_edgeSet_induce]
  rw [← card_map (Function.Embedding.subtype _) (s := s)] at hs ⊢
  refine le_mul_sub_two_add_one_of_two_le hΔ hs (two_mul_card_filter_mem_edgeSet_add_card_le _)
    (two_mul_card_filter_mem_edgeSet_le hH _) ?_
  intro hv
  obtain ⟨r, hr⟩ := Nat.even_mul_succ_self Δ
  grind [two_mul_card_filter_mem_edgeSet_lt hH (card_pos.1 (by grind)) hv.le
    (disjoint_map_subtype s)]

lemma card_filter_mem_edgeSet_induce_compl_le_of_three_le [Fintype α] [DecidableRel H.Adj] (hΔ : 3 ≤ Δ)
    (hH : ∀ x, H.degree x ≤ Δ) (s : Finset ↥((H.smallRegularPart Δ (Δ + 1))ᶜ : Set α))
    (hs : 3 ≤ #s) :
    #{e ∈ s.sym2 | e ∈ (H.induce ((H.smallRegularPart Δ (Δ + 1))ᶜ : Set α)).edgeSet} ≤
      ((Δ ^ 2 + Δ - 4) / (2 * (Δ - 1)) : ℝ) * (#s - 2) + 1 := by
  rw [card_filter_mem_edgeSet_induce]
  rw [← card_map (Function.Embedding.subtype _) (s := s)] at hs ⊢
  refine le_mul_sub_two_add_one_of_three_le hΔ hs (two_mul_card_filter_mem_edgeSet_add_card_le _)
    (two_mul_card_filter_mem_edgeSet_le hH _) ?_ ?_
  · intro hv
    obtain ⟨r, hr⟩ := Nat.even_mul_succ_self Δ
    grind [two_mul_card_filter_mem_edgeSet_lt hH (card_pos.1 (by grind)) (by grind)
      (disjoint_map_subtype s)]
  · intro hv
    exact two_mul_card_filter_mem_edgeSet_lt hH (card_pos.1 (by grind)) hv.le
      (disjoint_map_subtype s)

end SimpleGraph
end

namespace BddDegreeSizeRamseyViaContainers
open Finset Real
open scoped SimpleGraph
section CliqueDecomposition

def cliqueUnion {N : ℕ} (s : Finset (Finset (Fin N))) : SimpleGraph (Fin N) where
  Adj x y := x ≠ y ∧ ∃ Q ∈ s, x ∈ Q ∧ y ∈ Q
  symm := ⟨fun _ _ ⟨h, Q, hQ, hx, hy⟩ ↦ ⟨h.symm, Q, hQ, hy, hx⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩

variable {N κ : ℕ} {𝒞 : Finset (Finset (Fin N))}

lemma card_eq_of_isCliqueDecomposition
    (h𝒞 : (⊤ : SimpleGraph (Fin N)).IsCliqueDecomposition κ 𝒞) {Q : Finset (Fin N)} (hQ : Q ∈ 𝒞) :
    #Q = κ := by
  obtain ⟨h, -⟩ := h𝒞
  exact (h Q hQ).card_eq

lemma card_filter_exists_mem_sym2_le
    (h𝒞 : (⊤ : SimpleGraph (Fin N)).IsCliqueDecomposition κ 𝒞) {E : Finset (Sym2 (Fin N))}
    (hE : ∀ e ∈ E, ¬e.IsDiag) : #{Q ∈ 𝒞 | ∃ e ∈ E, e ∈ Q.sym2} ≤ #E := by
  grw [card_le_card (t := E.biUnion fun e ↦ {Q ∈ 𝒞 | e ∈ Q.sym2}) ?_, card_biUnion_le,
    sum_le_card_nsmul _ _ 1, smul_eq_mul, mul_one]
  · intro e he
    induction e using Sym2.ind with | _ x y => ?_
    simp only [card_le_one, mem_filter, mk_mem_sym2_iff]
    rintro Q₁ ⟨hQ₁, hx₁, hy₁⟩ Q₂ ⟨hQ₂, hx₂, hy₂⟩
    exact h𝒞.eq_of_mem_of_mem hQ₁ hQ₂ (by simpa using hE _ he) hx₁ hy₁ hx₂ hy₂
  · intro Q
    simp
    grind

lemma sum_card_offDiag_le {s : Finset (Finset (Fin N))} (hs : ∀ Q ∈ s, #Q = κ) :
    ∑ Q ∈ s, #Q.offDiag ≤ #s * κ ^ 2 := by
  grw [sum_le_card_nsmul _ _ (κ ^ 2), smul_eq_mul]
  intro Q hQ
  grind [offDiag_card]

lemma mul_le_card_mul_add
    (h𝒞 : (⊤ : SimpleGraph (Fin N)).IsCliqueDecomposition κ 𝒞) : N * N ≤ #𝒞 * κ ^ 2 + N := by
  classical
  grw [← sum_card_offDiag_le fun Q hQ ↦ card_eq_of_isCliqueDecomposition h𝒞 hQ,
    ← card_biUnion_le, ← card_le_card (s := (univ : Finset (Fin N)).offDiag)]
  · simp [offDiag_card, Nat.sub_add_cancel (Nat.le_mul_self N)]
  rintro ⟨x, y⟩ h
  obtain ⟨-, hcover⟩ := h𝒞
  obtain ⟨Q, ⟨hQ, hx, hy⟩, -⟩ := hcover (by simpa using h : (⊤ : SimpleGraph (Fin N)).Adj x y)
  simp only [mem_biUnion, mem_offDiag]
  exact ⟨Q, hQ, hx, hy, by simpa using h⟩

lemma card_le_sq (h𝒞 : (⊤ : SimpleGraph (Fin N)).IsCliqueDecomposition κ 𝒞)
    (hκ : 2 ≤ κ) : #𝒞 ≤ N ^ 2 := by
  classical
  rw [← filter_true_of_mem (s := 𝒞)
    (p := fun Q ↦ ∃ e ∈ (univ : Finset (Fin N)).offDiag.image Sym2.mk.uncurry, e ∈ Q.sym2)]
  · grw [card_filter_exists_mem_sym2_le h𝒞 (by
      simp
      rintro e x y h rfl
      simpa using h), card_image_le]
    simp [offDiag_card, sq]
  intro Q hQ
  obtain ⟨x, hx, y, hy, hxy⟩ :=
    one_lt_card.1 (by grind [card_eq_of_isCliqueDecomposition h𝒞 hQ] : 1 < #Q)
  exact ⟨s(x, y), mem_image.2 ⟨(x, y), by simpa using hxy, rfl⟩, by simp [hx, hy]⟩

lemma card_le_card_filter_le_card_inter_add
    (h𝒞 : (⊤ : SimpleGraph (Fin N)).IsCliqueDecomposition κ 𝒞) {r : ℕ} (hr : r < κ)
    (W : Finset (Fin N)) : #𝒞 ≤ #{Q ∈ 𝒞 | r ≤ #(Q ∩ W)} + #Wᶜ ^ 2 := by
  rw [← card_filter_add_card_filter_not (s := 𝒞) (fun Q ↦ r ≤ #(Q ∩ W))]
  gcongr
  grw [card_le_card (t := {Q ∈ 𝒞 | ∃ e ∈ Wᶜ.offDiag.image Sym2.mk.uncurry, e ∈ Q.sym2}) ?_,
    card_filter_exists_mem_sym2_le h𝒞 (by
      simp
      rintro e x y _ _ h rfl
      simpa using h), card_image_le, offDiag_card, sq]
  · grind
  intro Q hQ
  rw [mem_filter] at hQ ⊢
  obtain ⟨hQ, hQW⟩ := hQ
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1
    (by grind [card_eq_of_isCliqueDecomposition h𝒞 hQ, card_sdiff_add_card_inter] : 1 < #(Q \ W))
  rw [mem_sdiff] at hx hy
  obtain ⟨hxQ, hxW⟩ := hx
  obtain ⟨hyQ, hyW⟩ := hy
  exact ⟨hQ, s(x, y), mem_image.2 ⟨(x, y), by simp [hxW, hyW, hxy], rfl⟩, by simp [hxQ, hyQ]⟩

lemma card_filter_exists_adj_le
    (h𝒞 : (⊤ : SimpleGraph (Fin N)).IsCliqueDecomposition κ 𝒞) (R : SimpleGraph (Fin N))
    [DecidableRel R.Adj] : #{Q ∈ 𝒞 | ∃ x ∈ Q, ∃ y ∈ Q, R.Adj x y} ≤ R.edgeSet.ncard := by
  classical
  grw [card_le_card (t := {Q ∈ 𝒞 | ∃ e ∈ R.edgeFinset, e ∈ Q.sym2}) ?_,
    card_filter_exists_mem_sym2_le h𝒞 fun e he ↦ R.not_isDiag_of_mem_edgeSet (by simpa using he)]
  · simp [← Set.ncard_coe_finset]
  intro Q hQ
  simp only [mem_filter] at hQ ⊢
  obtain ⟨hQ, x, hx, y, hy, hxy⟩ := hQ
  exact ⟨hQ, s(x, y), by simpa using hxy, by simp [hx, hy]⟩

lemma ncard_edgeSet_cliqueUnion_le {s : Finset (Finset (Fin N))} (hs : ∀ Q ∈ s, #Q = κ) :
    (cliqueUnion s).edgeSet.ncard ≤ #s * κ ^ 2 := by
  classical
  grw [← sum_card_offDiag_le hs, ← card_biUnion_le, ← card_image_le (f := Sym2.mk.uncurry),
    ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_ (Finset.finite_toSet _)
  intro e he
  induction e using Sym2.ind with | _ x y => ?_
  obtain ⟨hxy, Q, hQ, hx, hy⟩ := he
  simp only [coe_image, coe_biUnion]
  refine ⟨(x, y), ?_, rfl⟩
  simp
  grind

lemma le_card_filter_le_card_inter {t n : ℕ}
    (h𝒞 : (⊤ : SimpleGraph (Fin N)).IsCliqueDecomposition κ 𝒞) {r : ℕ} (hr : r < κ)
    {W : Finset (Fin N)} (hW : N ≤ #W + t * n) (hN : 2 * κ * t * n ≤ N) (hN₂ : 2 ≤ N) :
    (N : ℝ) ^ 2 / (4 * κ ^ 2) ≤ #{Q ∈ 𝒞 | r ≤ #(Q ∩ W)} := by
  have hWc : 2 * κ * #Wᶜ ≤ N := by
    nlinarith [Nat.mul_le_mul_left (2 * κ)
      (by grind [card_add_card_compl, Fintype.card_fin] : #Wᶜ ≤ t * n)]
  have h : N ^ 2 ≤ #{Q ∈ 𝒞 | r ≤ #(Q ∩ W)} * (4 * κ ^ 2) := by
    nlinarith [mul_le_card_mul_add h𝒞, Nat.mul_le_mul_left (4 * κ ^ 2)
      (card_le_card_filter_le_card_inter_add h𝒞 hr W), Nat.mul_le_mul hWc hWc,
      Nat.mul_le_mul_left N hN₂]
  exact div_le_of_le_mul₀ (by positivity) (by positivity) (by exact_mod_cast h)

end CliqueDecomposition
end BddDegreeSizeRamseyViaContainers

-- BddDegreeSizeRamseyViaContainers.SimpleGraph.Ramsey
section

namespace BddDegreeSizeRamseyViaContainers

lemma two_le_ramseyBound {t k : ℕ} (ht : 1 ≤ t) (hk : 1 ≤ k) : 2 ≤ ramseyBound t k :=
  Nat.one_lt_pow (Nat.mul_ne_zero (by grind) (by grind)) (by grind)

end BddDegreeSizeRamseyViaContainers

namespace SimpleGraph

open BddDegreeSizeRamseyViaContainers

variable {V ι : Type*} [Fintype ι]

open Finset in
lemma exists_isNClique_of_iSup_clique [Nonempty ι] (G : ι → SimpleGraph V)
    (f : ι → ℕ) (s : Finset V) (hs : (⨆ i, G i).IsClique ↑s)
    (hc : (Fintype.card ι + 1) ^ ∑ i, f i ≤ s.card) :
    ∃ i, ∃ u ⊆ s, (G i).IsNClique (f i) u := by
  classical
  induction hn : ∑ i, f i using Nat.strong_induction_on generalizing f s with
  | _ n ih =>
    by_cases hz : ∃ i, f i = 0
    · obtain ⟨i, hi⟩ := hz
      exact ⟨i, ∅, empty_subset _, isNClique_empty.mpr hi⟩
    push Not at hz
    have hupd (i : ι) : ∑ j, Function.update f i (f i - 1) j + 1 = n := by
      rw [sum_update_of_mem (mem_univ i), ← hn,
        sum_eq_add_sum_sdiff_singleton_of_mem (mem_univ i)]
      grind
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 :=
      ⟨n - 1, by have := hupd (Classical.arbitrary ι); omega⟩
    rw [hn, pow_succ] at hc
    have hpow := Nat.one_le_pow m (Fintype.card ι + 1) (by omega)
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < s.card from lt_of_lt_of_le (by positivity) hc)
    let N (i : ι) := s.filter fun y => (G i).Adj x y
    have hN : ∃ i, (Fintype.card ι + 1) ^ m ≤ (N i).card := by
      by_contra! h
      have hsub : s.erase x ⊆ univ.biUnion N := by
        intro y hy
        obtain ⟨hne, hy'⟩ := mem_erase.mp hy
        obtain ⟨i, hi⟩ := iSup_adj.mp (hs hx hy' hne.symm)
        exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨hy',hi⟩⟩
      have hlt := (card_le_card hsub).trans card_biUnion_le
      have hsum := sum_lt_sum_of_nonempty (univ_nonempty : (univ : Finset ι).Nonempty)
        (fun i _ => h i)
      rw [sum_const, card_univ, smul_eq_mul] at hsum
      rw [card_erase_of_mem hx] at hlt
      rw [mul_comm, add_mul, one_mul] at hc
      omega
    obtain ⟨i, hi⟩ := hN
    have hNi : N i ⊆ s := filter_subset _ _
    obtain ⟨j, u, hu, hj⟩ := ih m (Nat.lt_succ_self _) (Function.update f i (f i - 1))
      (N i) (hs.subset (coe_subset.mpr hNi))
      (by rw [Nat.add_right_cancel (hupd i)]; exact hi) (Nat.add_right_cancel (hupd i))
    by_cases he : j = i
    · subst j
      rw [Function.update_self] at hj
      have hadj (y : V) (hy : y ∈ u) : (G i).Adj x y := (mem_filter.mp (hu hy)).2
      have hxu : x ∉ u := fun h => (hadj x h).ne rfl
      refine ⟨i, insert x u, insert_subset hx (hu.trans hNi), ?_, ?_⟩
      · rw [coe_insert, isClique_insert]
        exact ⟨hj.isClique, fun y hy _ => hadj y hy⟩
      · rw [card_insert_of_notMem hxu, hj.card_eq]
        exact Nat.sub_add_cancel (Nat.pos_of_ne_zero (hz i))
    · rw [Function.update_of_ne he] at hj
      exact ⟨j, u, hu.trans hNi, hj⟩

lemma cliqueFree_iSup_of_cliqueFree {t k : ℕ} (ht : 1 ≤ t) (hι : Fintype.card ι ≤ t)
    (hk : 1 ≤ k) {G : ι → SimpleGraph V} (hG : ∀ i, (G i).CliqueFree k) :
    (⨆ i, G i).CliqueFree (ramseyBound t k) := by
  classical
  intro s hs
  cases isEmpty_or_nonempty ι
  · rw [iSup_of_empty] at hs
    exact cliqueFree_bot (two_le_ramseyBound ht hk) s hs
  have h : (Fintype.card ι + 1) ^ ∑ _ : ι, k ≤ s.card := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hs.card_eq, ramseyBound]
    gcongr <;> omega
  obtain ⟨i, u, _, hu⟩ := exists_isNClique_of_iSup_clique G (fun _ => k) s hs.isClique h
  exact hG i u hu

end SimpleGraph
end

-- BddDegreeSizeRamseyViaContainers.Container.BoundedDegree
section

open Real

namespace BddDegreeSizeRamseyViaContainers.Containers

open Supersaturation (CWeight two_le_CWeight)

lemma CWeight_le_C (Δ : ℕ) (α : ℝ) : CWeight Δ α ≤ C Δ α := by
  unfold C
  nlinarith [two_le_CWeight Δ α, pow_le_pow_left₀ (by norm_num) (two_le_CWeight Δ α) 2]

lemma three_le_C (Δ : ℕ) (α : ℝ) : 3 ≤ C Δ α := by
  unfold C
  nlinarith [pow_le_pow_left₀ (by norm_num) (two_le_CWeight Δ α) 3]

lemma one_le_C (Δ : ℕ) (α : ℝ) : 1 ≤ C Δ α := by
  linarith [three_le_C Δ α]

noncomputable def fingerprintBound (Δ : ℕ) (α θ : ℝ) (N : ℕ) : ℝ :=
  2 ^ 15 * CWeight Δ α ^ 3 * N ^ (2 - 1 / θ) * log N ^ 2

lemma fingerprintBound_nonneg (Δ : ℕ) (α θ : ℝ) (N : ℕ) :
    0 ≤ fingerprintBound Δ α θ N := by
  have := two_le_CWeight Δ α
  unfold fingerprintBound
  positivity

lemma fingerprintBound_mul_le (Δ : ℕ) (α θ : ℝ) (N : ℕ) :
    fingerprintBound Δ α θ N * (3 * log N) ≤ C Δ α * N ^ (2 - 1 / θ) * log N ^ 3 := by
  have := two_le_CWeight Δ α
  rw [fingerprintBound, C]
  linarith [(by positivity : 0 ≤ CWeight Δ α ^ 3 * (N : ℝ) ^ (2 - 1 / θ) * log N ^ 3)]

end BddDegreeSizeRamseyViaContainers.Containers

namespace SimpleGraph

open BddDegreeSizeRamseyViaContainers
open BddDegreeSizeRamseyViaContainers.Containers Hypergraph
open BddDegreeSizeRamseyViaContainers.Supersaturation (CWeight deltaWeight two_le_CWeight
  deltaWeight_pos deltaWeight_lt)

variable {V U W : Type*} [Fintype V] {Δ : ℕ} {α θ : ℝ} {F : SimpleGraph W}

lemma one_le_log {N : ℕ} (hN : 3 ≤ N) : 1 ≤ log N := by
  rw [le_log_iff_exp_le (by positivity)]
  linarith [exp_one_lt_d9, (Nat.ofNat_le_cast.2 hN : (3 : ℝ) ≤ N)]

lemma choose_two_le (N : ℕ) : (N.choose 2 : ℝ) ≤ N ^ 2 / 2 := by
  rw [Nat.cast_choose_two]
  gcongr
  nlinarith

lemma ncard_edgeSet_le_sq (G : SimpleGraph V) :
    (G.edgeSet.ncard : ℝ) ≤ Fintype.card V ^ 2 := by
  classical
  grw [← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_le_card_choose_two, choose_two_le]
  linarith [sq_nonneg (Fintype.card V : ℝ)]

lemma log_mul_log_mul_choose_two_le {N : ℕ} (hN : 2 ≤ N) :
    log (N.choose 2) * log (N.choose 2) * N.choose 2 ≤ 2 * log N ^ 2 * N ^ 2 := by
  have hM : (1 : ℝ) ≤ N.choose 2 := Nat.one_le_cast.2 (Nat.choose_pos hN)
  have hlog : log (N.choose 2) ≤ 2 * log N := by
    calc log (N.choose 2) ≤ log ((N : ℝ) ^ 2) := by
          gcongr
          linarith [choose_two_le N, sq_nonneg (N : ℝ)]
      _ = 2 * log N := by simp [log_pow]
  calc log (N.choose 2) * log (N.choose 2) * N.choose 2
      ≤ (2 * log N) * (2 * log N) * (N ^ 2 / 2) := by
        gcongr
        exact choose_two_le N
    _ = 2 * log N ^ 2 * N ^ 2 := by ring

lemma pow_floor_le_exp {N : ℕ} (hN : 2 ≤ N) {x : ℝ} (hx : 0 ≤ x) :
    ((N : ℝ) ^ 2 + 1) ^ ⌊x⌋₊ ≤ exp (x * (3 * log N)) := by
  have hN₂ : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.2 hN
  have hlog : log ((N : ℝ) ^ 2 + 1) ≤ 3 * log N := by
    calc log ((N : ℝ) ^ 2 + 1) ≤ log ((N : ℝ) ^ 3) := by
          gcongr
          nlinarith
      _ = 3 * log N := by simp [log_pow]
  rw [← exp_log (by positivity : (0 : ℝ) < ((N : ℝ) ^ 2 + 1) ^ ⌊x⌋₊), log_pow, exp_le_exp]
  exact mul_le_mul (Nat.floor_le hx) hlog (log_nonneg (by nlinarith)) hx

lemma div_le_div_rpow_rpow {K N : ℝ} (hK : 1 ≤ K) (hθ : 1 ≤ θ) (hN : 0 < N) :
    K / N ≤ (K / N ^ (1 / θ)) ^ θ := by
  rw [div_rpow (by positivity) (by positivity), ← rpow_mul hN.le,
    one_div_mul_cancel (by positivity), rpow_one]
  gcongr
  simpa using rpow_le_rpow_of_exponent_le hK hθ

lemma fingerprint_le_fingerprintBound {N : ℕ} (hN : 2 ≤ N) :
    2 ^ 14 * (CWeight Δ α / N ^ (1 / θ)) * log (N.choose 2) * log (N.choose 2) * N.choose 2 /
      deltaWeight Δ α ≤ fingerprintBound Δ α θ N := by
  have hK := two_le_CWeight Δ α
  have hN₀ : (0 : ℝ) < N := by positivity
  calc 2 ^ 14 * (CWeight Δ α / N ^ (1 / θ)) * log (N.choose 2) * log (N.choose 2) *
        N.choose 2 / deltaWeight Δ α
      = 2 ^ 14 * CWeight Δ α ^ 3 * (log (N.choose 2) * log (N.choose 2) * N.choose 2) /
          N ^ (1 / θ) := by
        unfold deltaWeight
        field_simp
    _ ≤ 2 ^ 14 * CWeight Δ α ^ 3 * (2 * log N ^ 2 * N ^ 2) / N ^ (1 / θ) := by
        grw [log_mul_log_mul_choose_two_le hN]
    _ = fingerprintBound Δ α θ N := by
        rw [fingerprintBound, rpow_sub hN₀, rpow_two]
        field_simp

lemma choose_two_le_fingerprintBound {N : ℕ} (hN : 3 ≤ N)
    (hq : deltaWeight Δ α ≤ CWeight Δ α / N ^ (1 / θ)) :
    N.choose 2 ≤ fingerprintBound Δ α θ N := by
  have hK := two_le_CWeight Δ α
  have hNθ : (N : ℝ) ^ (1 / θ) ≤ CWeight Δ α ^ 3 := by
    rw [deltaWeight, div_le_div_iff₀ (by positivity) (by positivity)] at hq
    nlinarith
  calc (N.choose 2 : ℝ) ≤ N ^ 2 / 2 := choose_two_le N
    _ = N ^ (2 - 1 / θ) * N ^ (1 / θ) / 2 := by
        rw [← rpow_add (by positivity), sub_add_cancel, rpow_two]
    _ ≤ 2 ^ 15 * CWeight Δ α ^ 3 * N ^ (2 - 1 / θ) * 1 := by
        grw [hNθ]
        linarith [(by positivity : 0 ≤ (N : ℝ) ^ (2 - 1 / θ) * CWeight Δ α ^ 3)]
    _ ≤ fingerprintBound Δ α θ N := by
        rw [fingerprintBound]
        gcongr
        exact one_le_pow₀ (one_le_log hN)

lemma three_le_card [Fintype U] [Nonempty U]
    (hN : C Δ α * Fintype.card U ≤ Fintype.card V) : 3 ≤ Fintype.card V := by
  have hU : (1 : ℝ) ≤ Fintype.card U := Nat.one_le_cast.2 Fintype.card_pos
  exact_mod_cast (by nlinarith [three_le_C Δ α] : (3 : ℝ) ≤ Fintype.card V)

lemma ncard_setOf_ncard_edgeSet_le_exp (hN : 2 ≤ Fintype.card V) {s : ℝ}
    (hs : 0 ≤ s) :
    {G : SimpleGraph V | G.edgeSet.ncard ≤ s}.ncard ≤ exp (s * (3 * log (Fintype.card V))) := by
  simp_rw [← Nat.le_floor_iff hs]
  grw [ncard_setOf_ncard_edgeSet_le_le]
  exact_mod_cast pow_floor_le_exp hN hs

lemma exists_le_free_of_not_deleteFar {X : SimpleGraph V} [DecidableRel X.Adj] {r : ℝ}
    (h : ¬ X.DeleteFar (fun G ↦ F.Free G) r) :
    ∃ X' ≤ X, F.Free X' ∧ ((X.edgeSet \ X'.edgeSet).ncard : ℝ) ≤ r := by
  simp only [DeleteFar, not_forall, not_le] at h
  obtain ⟨s, hs, hfree, hlt⟩ := h
  refine ⟨X.deleteEdges s, deleteEdges_le _, hfree, ?_⟩
  rw [edgeSet_deleteEdges, Set.sdiff_sdiff_right_self,
    Set.inter_eq_right.2 (by simpa [← coe_edgeFinset] using hs), Set.ncard_coe_finset]
  exact hlt.le

def IsFingerprintContainers (Δ : ℕ) (α θ : ℝ) (H : SimpleGraph U) (F : SimpleGraph W)
    (𝒮 : Set (SimpleGraph V)) (Cont : SimpleGraph V → SimpleGraph V) : Prop :=
  (∀ S ∈ 𝒮, S.edgeSet.ncard ≤ fingerprintBound Δ α θ (Fintype.card V)) ∧
    (∀ G : SimpleGraph V, H.Free G → ∃ S ∈ 𝒮, G ≤ Cont S) ∧
    ∀ S ∈ 𝒮, ∃ X' ≤ Cont S, F.Free X' ∧
      ((Cont S).edgeSet \ X'.edgeSet).ncard ≤ α * (Fintype.card V).choose 2

lemma card_toFinset_image_le_exp {𝒮 : Set (SimpleGraph V)}
    (Cont : SimpleGraph V → SimpleGraph V) (hN : 3 ≤ Fintype.card V)
    (h𝒮 : ∀ S ∈ 𝒮, S.edgeSet.ncard ≤ fingerprintBound Δ α θ (Fintype.card V)) :
    (Set.toFinite (Cont '' 𝒮)).toFinset.card ≤
      exp (C Δ α * Fintype.card V ^ (2 - 1 / θ) * log (Fintype.card V) ^ 3) := by
  rw [← Set.ncard_eq_toFinset_card _]
  grw [Set.ncard_image_le (Set.toFinite _), Set.ncard_le_ncard (t := {S : SimpleGraph V |
      S.edgeSet.ncard ≤ fingerprintBound Δ α θ (Fintype.card V)}) h𝒮 (Set.toFinite _),
    ncard_setOf_ncard_edgeSet_le_exp (by grind) (fingerprintBound_nonneg ..),
    fingerprintBound_mul_le]

lemma IsFingerprintContainers.exists_containers {H : SimpleGraph U}
    {𝒮 : Set (SimpleGraph V)} {Cont : SimpleGraph V → SimpleGraph V}
    (h : IsFingerprintContainers Δ α θ H F 𝒮 Cont) (hN : 3 ≤ Fintype.card V) :
    ∃ 𝒳 : Finset (SimpleGraph V),
      𝒳.card ≤ exp (C Δ α * Fintype.card V ^ (2 - 1 / θ) * log (Fintype.card V) ^ 3) ∧
      (∀ G : SimpleGraph V, H.Free G → ∃ X ∈ 𝒳, G ≤ X) ∧
      ∀ X ∈ 𝒳, ∃ X' ≤ X, F.Free X' ∧
        ((X.edgeSet \ X'.edgeSet).ncard : ℝ) ≤ α * (Fintype.card V).choose 2 := by
  obtain ⟨hcard, hcont, hfree⟩ := h
  refine ⟨(Set.toFinite (Cont '' 𝒮)).toFinset, card_toFinset_image_le_exp Cont hN hcard, ?_, ?_⟩
  · intro G hG
    obtain ⟨S, hS, hGS⟩ := hcont G hG
    exact ⟨Cont S, by simpa using ⟨S, hS, rfl⟩, hGS⟩
  · intro X hX
    obtain ⟨S, hS, rfl⟩ := by simpa using hX
    exact hfree S hS

variable [Fintype U] {H : SimpleGraph U} [DecidableRel H.Adj]

lemma exists_isFingerprintContainers_of_lt [Nonempty U] (hΔ : 1 ≤ Δ) (hα : 0 < α)
    (hθ : 1 ≤ θ) (hH : ∀ x, H.degree x ≤ Δ) (φ : H →g F)
    (hHθ : ∀ s : Finset U, 3 ≤ s.card →
      (s.sym2.filter (· ∈ H.edgeSet)).card ≤ θ * (s.card - 2) + 1)
    (hN : C Δ α * Fintype.card U ≤ Fintype.card V)
    (hq : CWeight Δ α / (Fintype.card V : ℝ) ^ (1 / θ) < deltaWeight Δ α) :
    ∃ (𝒮 : Set (SimpleGraph V)) (Cont : SimpleGraph V → SimpleGraph V),
      IsFingerprintContainers Δ α θ H F 𝒮 Cont := by
  classical
  have hK := two_le_CWeight Δ α
  have hN₃ := three_le_card hN
  have hM : 2 ≤ V(copyHypergraph H V).ncard := by
    rw [ncard_vertexSet_copyHypergraph]
    exact (Nat.choose_le_choose 2 hN₃).trans' (by norm_num)
  obtain ⟨𝒞, h𝒞⟩ := exists_containers_cover hM hM
    (fun e he ↦ Set.ncard_le_ncard (subset_vertexSet_of_mem_edgeSet he) (Set.toFinite _))
    (by positivity) hq (deltaWeight_lt Δ α)
  refine ⟨fromEdgeSet '' 𝒞.fingerprints, fun S ↦ fromEdgeSet (𝒞.container S.edgeSet), ?_, ?_, ?_⟩
  · rintro _ ⟨S, hS, rfl⟩
    obtain ⟨hcard, -⟩ := h𝒞 S hS
    rw [edgeSet_fromEdgeSet_eq_of_subset (𝒞.fingerprint_subset_vertexSet S hS)]
    grw [hcard, ncard_vertexSet_copyHypergraph]
    exact fingerprint_le_fingerprintBound (by grind)
  · intro G hG
    have hI := isIndep_copyHypergraph_iff.2 hG
    refine ⟨_, ⟨_, 𝒞.fingerprint_mem _ hI, rfl⟩, ?_⟩
    simpa [edgeSet_fromEdgeSet_eq_of_subset
      (𝒞.fingerprint_subset_vertexSet _ (𝒞.fingerprint_mem _ hI))] using 𝒞.subset_container _ hI
  · rintro _ ⟨S, hS, rfl⟩
    obtain ⟨-, 𝒢, -, h𝒢, hcov, hw⟩ := h𝒞 S hS
    beta_reduce
    rw [edgeSet_fromEdgeSet_eq_of_subset (𝒞.fingerprint_subset_vertexSet S hS)]
    rw [← edgeSet_fromEdgeSet_eq_of_subset (𝒞.container_subset_vertexSet S hS)] at hcov hw
    have := deltaWeight_pos Δ α
    grw [ncard_edgeSet_le_sq] at hw
    exact exists_le_free_of_not_deleteFar (not_deleteFar_of_covers_copyHypergraph hΔ hα hθ hH φ
      hHθ (by grw [CWeight_le_C, hN]) (by positivity) (by linarith [deltaWeight_lt Δ α])
      (div_le_div_rpow_rpow (by linarith) hθ (by positivity)) h𝒢 hcov hw)

lemma exists_isFingerprintContainers_of_le [Nonempty U] (hΔ : 1 ≤ Δ) (hα : 0 < α)
    (hH : ∀ x, H.degree x ≤ Δ) (φ : H →g F) (hN : C Δ α * Fintype.card U ≤ Fintype.card V)
    (hq : deltaWeight Δ α ≤ CWeight Δ α / (Fintype.card V : ℝ) ^ (1 / θ)) :
    ∃ (𝒮 : Set (SimpleGraph V)) (Cont : SimpleGraph V → SimpleGraph V),
      IsFingerprintContainers Δ α θ H F 𝒮 Cont := by
  classical
  refine ⟨{G | H.Free G}, id, ?_, fun G hG ↦ ⟨G, hG, le_rfl⟩, ?_⟩
  · intro S _
    grw [← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_le_card_choose_two]
    exact choose_two_le_fingerprintBound (three_le_card hN) hq
  have hCN : Supersaturation.C Δ α * Fintype.card U ≤ Fintype.card V := by
    grw [← hN, ← CWeight_le_C, CWeight, ← le_max_right 1 (Supersaturation.C Δ α)]
    nlinarith [Supersaturation.C_pos hΔ hα, (Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card U)]
  intro S hS
  apply exists_le_free_of_not_deleteFar
  intro hfar
  obtain ⟨f, -⟩ := exists_copy_forall_not_le_map_of_deleteFar (𝓕 := ∅) hΔ hα (by simp) (by simp)
    le_rfl hH φ hCN hfar
  exact hS ⟨f⟩

theorem exists_containers_of_degree_le {Δ : ℕ} {α θ : ℝ} (hΔ : 1 ≤ Δ) (hα : 0 < α)
    (hθ : 1 ≤ θ) {F : SimpleGraph W} {H : SimpleGraph U} [DecidableRel H.Adj]
    (hH : ∀ x, H.degree x ≤ Δ) (φ : H →g F) (hHθ : ∀ s : Finset U, 3 ≤ s.card →
      (s.sym2.filter (· ∈ H.edgeSet)).card ≤ θ * (s.card - 2) + 1)
    (hN : C Δ α * Fintype.card U ≤ Fintype.card V) :
    ∃ 𝒳 : Finset (SimpleGraph V),
      𝒳.card ≤ exp (C Δ α * Fintype.card V ^ (2 - 1 / θ) * log (Fintype.card V) ^ 3) ∧
      (∀ G : SimpleGraph V, H.Free G → ∃ X ∈ 𝒳, G ≤ X) ∧
      ∀ X ∈ 𝒳, ∃ X' ≤ X, F.Free X' ∧
        ((X.edgeSet \ X'.edgeSet).ncard : ℝ) ≤ α * (Fintype.card V).choose 2 := by
  obtain hU | hU := isEmpty_or_nonempty U
  · exact ⟨∅, by simpa using (exp_pos _).le, fun G hG ↦ (hG .of_isEmpty).elim, by simp⟩
  obtain ⟨𝒮, Cont, h⟩ : ∃ (𝒮 : Set (SimpleGraph V)) (Cont : SimpleGraph V → SimpleGraph V),
      IsFingerprintContainers Δ α θ H F 𝒮 Cont := by
    obtain hq | hq := lt_or_ge (CWeight Δ α / (Fintype.card V : ℝ) ^ (1 / θ)) (deltaWeight Δ α)
    · exact exists_isFingerprintContainers_of_lt hΔ hα hθ hH φ hHθ hN hq
    · exact exists_isFingerprintContainers_of_le hΔ hα hH φ hN hq
  exact h.exists_containers (three_le_card hN)

end SimpleGraph
end

-- BddDegreeSizeRamseyViaContainers.Probability.Binomial
section

open Finset Real unitInterval MeasureTheory
open scoped SimpleGraph

namespace BddDegreeSizeRamseyViaContainers

variable {ι : Type*}

lemma sum_powerset_pow_mul_pow (A : Finset ι) (p : ℝ) :
    ∑ s ∈ A.powerset, p ^ #s * (1 - p) ^ (#A - #s) = 1 := by
  simp [sum_pow_mul_eq_add_pow]

lemma sum_powerset_filter_card_le_le (A : Finset ι) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (a : ℝ) :
    ∑ s ∈ A.powerset with #s ≤ a, p ^ #s * (1 - p) ^ (#A - #s) ≤
      2 ^ a * exp (-(p * #A) / 2) := by
  have h₁ := sub_nonneg.2 hp₁
  calc ∑ s ∈ A.powerset with #s ≤ a, p ^ #s * (1 - p) ^ (#A - #s)
      ≤ ∑ s ∈ A.powerset with #s ≤ a, 2 ^ a * ((p / 2) ^ #s * (1 - p) ^ (#A - #s)) := by
        apply sum_le_sum
        intro s hs
        obtain ⟨-, hs⟩ := mem_filter.1 hs
        rw [← mul_assoc]
        gcongr
        calc p ^ #s = 2 ^ (#s : ℝ) * (p / 2) ^ #s := by rw [rpow_natCast, div_pow]; field_simp
          _ ≤ 2 ^ a * (p / 2) ^ #s := by gcongr; exact one_le_two
    _ ≤ ∑ s ∈ A.powerset, 2 ^ a * ((p / 2) ^ #s * (1 - p) ^ (#A - #s)) := by
        gcongr
        exact filter_subset _ _
    _ = 2 ^ a * (1 - p / 2) ^ #A := by rw [← mul_sum, sum_pow_mul_eq_add_pow]; ring_nf
    _ ≤ 2 ^ a * exp (-(p / 2)) ^ #A := by
        gcongr
        · linarith
        · exact one_sub_le_exp_neg _
    _ = 2 ^ a * exp (-(p * #A) / 2) := by rw [← exp_nat_mul]; ring_nf

lemma sum_powerset_filter_le_card_le (A : Finset ι) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (b : ℝ) :
    ∑ s ∈ A.powerset with b ≤ #s, p ^ #s * (1 - p) ^ (#A - #s) ≤ exp (2 * p * #A - b) := by
  have h₁ := sub_nonneg.2 hp₁
  calc ∑ s ∈ A.powerset with b ≤ #s, p ^ #s * (1 - p) ^ (#A - #s)
      ≤ ∑ s ∈ A.powerset with b ≤ #s,
          exp (-b) * ((exp 1 * p) ^ #s * (1 - p) ^ (#A - #s)) := by
        apply sum_le_sum
        intro s hs
        rw [mem_filter] at hs
        rw [mul_pow, ← exp_nat_mul, mul_one, ← mul_assoc, ← mul_assoc, ← exp_add,
          mul_assoc]
        exact le_mul_of_one_le_left (by positivity) (one_le_exp (by linarith))
    _ ≤ ∑ s ∈ A.powerset, exp (-b) * ((exp 1 * p) ^ #s * (1 - p) ^ (#A - #s)) := by
        gcongr
        exact filter_subset _ _
    _ = exp (-b) * (exp 1 * p + (1 - p)) ^ #A := by rw [← mul_sum, sum_pow_mul_eq_add_pow]
    _ ≤ exp (-b) * exp (2 * p) ^ #A := by
        gcongr
        grw [← add_one_le_exp]
        nlinarith [exp_one_lt_d9]
    _ = exp (2 * p * #A - b) := by rw [← exp_nat_mul, ← exp_add]; ring_nf

variable [DecidableEq ι]

lemma sum_powerset_union_filter_inter {B C : Finset ι} (hBC : Disjoint B C)
    (P : Finset ι → Prop) [DecidablePred P] (p : ℝ) :
    ∑ s ∈ (B ∪ C).powerset with P (s ∩ B), p ^ #s * (1 - p) ^ (#(B ∪ C) - #s) =
      ∑ s ∈ B.powerset with P s, p ^ #s * (1 - p) ^ (#B - #s) := by
  induction C using Finset.induction_on with
  | empty =>
    rw [union_empty, filter_congr fun s hs ↦ by rw [inter_eq_left.2 (mem_powerset.1 hs)]]
  | insert a C ha ih =>
    obtain ⟨haB, hBC⟩ := disjoint_insert_right.1 hBC
    have ha' : a ∉ B ∪ C := by grind
    rw [union_insert, ← ih hBC, sum_filter, sum_filter, sum_powerset_insert ha',
      ← sum_add_distrib]
    congr! 1 with s hs
    rw [mem_powerset] at hs
    rw [insert_inter_of_notMem haB, card_insert_of_notMem ha',
      card_insert_of_notMem fun h ↦ ha' (hs h), Nat.add_sub_add_right,
      Nat.sub_add_comm (card_le_card hs)]
    grind

lemma sum_powerset_filter_inter {A B : Finset ι} (hBA : B ⊆ A) (P : Finset ι → Prop)
    [DecidablePred P] (p : ℝ) :
    ∑ s ∈ A.powerset with P (s ∩ B), p ^ #s * (1 - p) ^ (#A - #s) =
      ∑ s ∈ B.powerset with P s, p ^ #s * (1 - p) ^ (#B - #s) := by
  rw [← union_sdiff_of_subset hBA]
  exact sum_powerset_union_filter_inter disjoint_sdiff P p

end BddDegreeSizeRamseyViaContainers

end

section

open Finset

namespace SimpleGraph

variable {V : Type*} [Fintype V]

lemma exists_forall_adj_ne_of_degree_le {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ}
    (hG : ∀ x, G.degree x ≤ Δ) (s : Finset V) :
    ∃ c : V → Fin (Δ + 1), ∀ x ∈ s, ∀ y ∈ s, G.Adj x y → c x ≠ c y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ 0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨i, -, hi⟩ := exists_mem_notMem_of_card_lt_card (s := (G.neighborFinset a).image c)
      (t := univ) (card_image_le.trans_lt (by simpa [Nat.lt_add_one_iff] using hG a))
    refine ⟨Function.update c a i, ?_⟩
    intro x hx y hy hxy
    have hne := hxy.ne
    grind [Function.update_apply, Adj.symm, mem_neighborFinset]

lemma nonempty_hom_top_of_degree_le {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ}
    (hG : ∀ x, G.degree x ≤ Δ) : Nonempty (G →g (⊤ : SimpleGraph (Fin (Δ + 1)))) := by
  obtain ⟨c, hc⟩ := exists_forall_adj_ne_of_degree_le hG univ
  exact ⟨⟨c, fun h ↦ by simpa using hc _ (mem_univ _) _ (mem_univ _) h⟩⟩

end SimpleGraph
end

/- Choose lines independently. For each possible tuple of containers
   and each admissible surviving vertex set W, we need more selected
   lines meeting W in many points than lines hit by exceptional edges.
   The exponential tail bounds allow a union bound over these choices. -/

-- BddDegreeSizeRamseyViaContainers.SizeRamsey
section

open Finset Real
open scoped SimpleGraph

namespace BddDegreeSizeRamseyViaContainers

open SizeRamsey

section Constants

variable {n N Δ t : ℕ}

lemma two_le_k : 2 ≤ k Δ t := by
  exact (Nat.exists_infinite_primes (ramseyBound t (Δ + 2) + 1)).choose_spec.2.two_le

lemma one_le_θ (hΔ : 3 ≤ Δ) : 1 ≤ θ Δ := by
  have : (3 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  rw [θ, le_div_iff₀ (by linarith)]
  nlinarith

lemma α_pos (ht : 1 ≤ t) : 0 < α Δ t := by
  have : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have : (2 : ℝ) ≤ k Δ t := by exact_mod_cast two_le_k
  rw [α]
  positivity

lemma t_mul_α (ht : 1 ≤ t) : t * α Δ t = 1 / (64 * k Δ t ^ 2) := by
  have : (1 : ℝ) ≤ t := by exact_mod_cast ht
  rw [α]
  field_simp

lemma C'_pos : 0 < C' Δ t := by
  have : (2 : ℝ) ≤ k Δ t := by exact_mod_cast two_le_k
  have := Containers.one_le_C Δ (α Δ t)
  rw [C']
  positivity

lemma le_of_k_mul_K_mul_le (hn : 1 ≤ n) (hN : k Δ t * K Δ t * n ≤ N) :
    2 * t + 3 ≤ N ∧ 2 * k Δ t * t * n ≤ N ∧ Containers.C Δ (α Δ t) * n ≤ N ∧
      ((6 * θ Δ) ^ 3 * C' Δ t) ^ (2 * θ Δ) ≤ N := by
  have hKn : K Δ t * n ≤ N := by
    grw [← hN, ← (by grind [two_le_k] : 1 ≤ k Δ t)]
    simp
  have hKN : K Δ t ≤ N := by
    grw [← hKn, ← hn]
    simp
  refine ⟨by grind [K], ?_, ?_, ?_⟩
  · grw [← hN, mul_assoc 2, mul_comm 2, mul_assoc (k Δ t)]
    gcongr
    grind [K]
  · grw [Nat.le_ceil (Containers.C Δ (α Δ t))]
    exact_mod_cast (Nat.mul_le_mul_right n (by grind [K])).trans hKn
  · grw [Nat.le_ceil (((6 * θ Δ) ^ 3 * C' Δ t) ^ (2 * θ Δ))]
    exact_mod_cast (by grind [K] : ⌈((6 * θ Δ) ^ 3 * C' Δ t) ^ (2 * θ Δ)⌉₊ ≤ K Δ t).trans hKN

end Constants

section Deterministic

variable {N n Δ t : ℕ}

lemma le_card_filter_forall_mem_add (U : Fin t → Finset (Fin N))
    (hU : ∀ i, N ≤ #(U i) + n) : N ≤ #{x | ∀ i, x ∈ U i} + t * n := by
  classical
  have : #({x | ∀ i, x ∈ U i} : Finset (Fin N))ᶜ ≤ t * n := by
    grw [card_le_card (t := univ.biUnion fun i ↦ (U i)ᶜ), card_biUnion_le,
      sum_le_card_nsmul _ _ n]
    · simp
    · intro i _
      grind [card_compl, Fintype.card_fin]
    · intro x
      simp
  grind [card_add_card_compl, Fintype.card_fin]

lemma exists_cliqueFree_restrict_sdiff_of_free (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] [DecidableEq (SimpleGraph (Fin N))] {𝒳 : Finset (SimpleGraph (Fin N))}
    (X' : SimpleGraph (Fin N) → SimpleGraph (Fin N))
    (h𝒳 : ∀ G : SimpleGraph (Fin N),
      (H.induce ((H.smallRegularPart Δ (Δ + 1))ᶜ : Set (Fin n))).Free G → ∃ X ∈ 𝒳, G ≤ X)
    (hX' : ∀ X ∈ 𝒳, (X' X).CliqueFree (Δ + 1)) {G : SimpleGraph (Fin N)} (hG : H.Free G) :
    ∃ U : Finset (Fin N), N ≤ #U + n ∧ ∃ X ∈ insert ⊥ 𝒳,
      ((G \ (X \ X' X)).restrict U).CliqueFree (Δ + 2) := by
  classical
  obtain h | ⟨U, hU, hUc⟩ :=
    SimpleGraph.free_induce_compl_or_exists_cliqueFree_restrict Δ (Δ + 1) (by grind) hG
  · obtain ⟨X, hX, hGX⟩ := h𝒳 _ h
    refine ⟨univ, by simp, X, mem_insert_of_mem hX, ((hX' X hX).mono (by grind)).anti ?_⟩
    intro x y h
    simp only [SimpleGraph.restrict_adj, SimpleGraph.sdiff_adj, not_and, not_not] at h
    obtain ⟨⟨hxy, hX'xy⟩, -⟩ := h
    exact hX'xy (hGX hxy)
  · refine ⟨U, by simpa using hU, ⊥, mem_insert_self _ _, hUc.anti ?_⟩
    intro x y h
    simp only [SimpleGraph.restrict_adj, SimpleGraph.sdiff_adj] at h ⊢
    obtain ⟨⟨hxy, -⟩, hxU⟩ := h
    exact ⟨hxy, hxU⟩

lemma exists_cliqueFree_restrict_sdiff (ht : 1 ≤ t) (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] [DecidableEq (SimpleGraph (Fin N))] {𝒳 : Finset (SimpleGraph (Fin N))}
    (X' : SimpleGraph (Fin N) → SimpleGraph (Fin N))
    (h𝒳 : ∀ G : SimpleGraph (Fin N),
      (H.induce ((H.smallRegularPart Δ (Δ + 1))ᶜ : Set (Fin n))).Free G → ∃ X ∈ 𝒳, G ≤ X)
    (hX' : ∀ X ∈ 𝒳, (X' X).CliqueFree (Δ + 1)) {G : SimpleGraph (Fin N)}
    (χ : G.EdgeLabeling (Fin t)) (hχ : ∀ i, H.Free (χ.labelGraph i)) :
    ∃ W : Finset (Fin N), N ≤ #W + t * n ∧ ∃ Xs ∈ Fintype.piFinset fun _ : Fin t ↦ insert ⊥ 𝒳,
      (G.restrict W \ ⨆ i, Xs i \ X' (Xs i)).CliqueFree (ramseyBound t (Δ + 2)) := by
  classical
  choose U hU Xs hXs hUX using fun i ↦ exists_cliqueFree_restrict_sdiff_of_free H X' h𝒳 hX' (hχ i)
  refine ⟨({x | ∀ i, x ∈ U i} : Finset (Fin N)), le_card_filter_forall_mem_add U hU, Xs,
    Fintype.mem_piFinset.2 hXs,
    (SimpleGraph.cliqueFree_iSup_of_cliqueFree ht (by simp) (by grind) hUX).anti ?_⟩
  intro x y h
  simp only [SimpleGraph.sdiff_adj, SimpleGraph.restrict_adj, SimpleGraph.iSup_adj, coe_filter,
    mem_univ, true_and, not_exists] at h ⊢
  obtain ⟨⟨hxy, hx, hy⟩, hR⟩ := h
  rw [← χ.iSup_labelGraph, SimpleGraph.iSup_adj] at hxy
  obtain ⟨i, hi⟩ := hxy
  exact ⟨i, ⟨hi, hR i⟩, hx i, hy i⟩

lemma card_inter_filter_le_card_inter_filter {𝒞 s : Finset (Finset (Fin N))}
    {W : Finset (Fin N)} {R : SimpleGraph (Fin N)} [DecidableRel R.Adj] {r : ℕ}
    (h : ((cliqueUnion s).restrict W \ R).CliqueFree r) :
    #(s ∩ {Q ∈ 𝒞 | r ≤ #(Q ∩ W)}) ≤ #(s ∩ {Q ∈ 𝒞 | ∃ x ∈ Q, ∃ y ∈ Q, R.Adj x y}) := by
  apply card_le_card
  intro Q hQ
  simp only [mem_inter, mem_filter] at hQ ⊢
  obtain ⟨hQs, hQ𝒞, hr⟩ := hQ
  refine ⟨hQs, hQ𝒞, ?_⟩
  by_contra! hR
  obtain ⟨S, hSQ, hS⟩ := exists_subset_card_eq hr
  refine h S ⟨?_, hS⟩
  intro x hx y hy hxy
  obtain ⟨hxQ, hxW⟩ := mem_inter.1 (hSQ hx)
  obtain ⟨hyQ, hyW⟩ := mem_inter.1 (hSQ hy)
  simp only [SimpleGraph.sdiff_adj, SimpleGraph.restrict_adj, mem_coe]
  exact ⟨⟨⟨hxy, Q, hQs, hxQ, hyQ⟩, hxW, hyW⟩, hR x hxQ y hyQ⟩

lemma ncard_edgeSet_iSup_sdiff_le [DecidableEq (SimpleGraph (Fin N))]
    {𝒳 : Finset (SimpleGraph (Fin N))} {X' : SimpleGraph (Fin N) → SimpleGraph (Fin N)} {a : ℝ}
    (ha : 0 ≤ a) (hX' : ∀ X ∈ 𝒳, (X.edgeSet \ (X' X).edgeSet).ncard ≤ a)
    {Xs : Fin t → SimpleGraph (Fin N)} (hXs : Xs ∈ Fintype.piFinset fun _ ↦ insert ⊥ 𝒳) :
    (⨆ i, Xs i \ X' (Xs i)).edgeSet.ncard ≤ t * a := by
  rw [SimpleGraph.edgeSet_iSup]
  grw [Set.ncard_iUnion_le_of_fintype]
  push_cast
  grw [sum_le_card_nsmul univ _ a ?_]
  · simp
  intro i _
  rw [SimpleGraph.edgeSet_sdiff]
  rcases mem_insert.1 (Fintype.mem_piFinset.1 hXs i) with h | h
  · simp [h, ha]
  · exact hX' _ h

end Deterministic

section Probability

variable {β ι : Type*} {𝒞 : Finset β} {p : ℝ}

lemma sum_filter_le_sum_filter_add_sum_filter {f : β → ℝ} {s : Finset β}
    (hf : ∀ x ∈ s, 0 ≤ f x) {P Q R : β → Prop} [DecidablePred P] [DecidablePred Q]
    [DecidablePred R] (h : ∀ x ∈ s, P x → Q x ∨ R x) :
    ∑ x ∈ s with P x, f x ≤ ∑ x ∈ s with Q x, f x + ∑ x ∈ s with R x, f x := by
  rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro x hx
  grind [hf x hx, h x hx]

lemma pow_mul_pow_nonneg (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (s : Finset β) :
    0 ≤ p ^ #s * (1 - p) ^ (#𝒞 - #s) :=
  mul_nonneg (pow_nonneg hp₀ _) (pow_nonneg (sub_nonneg.2 hp₁) _)

lemma exists_subset_forall_not_of_sum_le (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (P : Finset β → Prop) [DecidablePred P] (A : Finset ι) (E : ι → Finset β → Prop)
    [∀ i, DecidablePred (E i)] {a b : ℝ}
    (hP : ∑ s ∈ 𝒞.powerset with P s, p ^ #s * (1 - p) ^ (#𝒞 - #s) ≤ a)
    (hE : ∀ i ∈ A, ∑ s ∈ 𝒞.powerset with E i s, p ^ #s * (1 - p) ^ (#𝒞 - #s) ≤ b)
    (h : a + #A * b < 1) :
    ∃ s ⊆ 𝒞, ¬P s ∧ ∀ i ∈ A, ¬E i s := by
  by_contra! h'
  suffices ∑ s ∈ 𝒞.powerset with ¬P s, p ^ #s * (1 - p) ^ (#𝒞 - #s) ≤
      ∑ i ∈ A, ∑ s ∈ 𝒞.powerset with E i s, p ^ #s * (1 - p) ^ (#𝒞 - #s) by
    grw [sum_le_card_nsmul A _ b hE, nsmul_eq_mul] at this
    linarith [sum_filter_add_sum_filter_not 𝒞.powerset P fun s ↦ p ^ #s * (1 - p) ^ (#𝒞 - #s),
      sum_powerset_pow_mul_pow 𝒞 p]
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro s hs
  have := pow_mul_pow_nonneg hp₀ hp₁ (𝒞 := 𝒞) s
  by_cases hP : P s
  · simp only [hP, not_true_eq_false, ite_false]
    apply sum_nonneg
    grind
  obtain ⟨i, hi, hE⟩ := h' s (mem_powerset.1 hs) hP
  simp only [hP, not_false_eq_true, ite_true]
  grw [← single_le_sum (f := fun j ↦ if E j s then _ else 0) (by grind) hi]
  simp [hE]

lemma sum_powerset_filter_card_inter_le_le [DecidableEq β] (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    {I T : Finset β} (hI : I ⊆ 𝒞) (hT : T ⊆ 𝒞) {M : ℝ} (hM : M ≤ #I) (hTM : 16 * #T ≤ M) :
    ∑ s ∈ 𝒞.powerset with #(s ∩ I) ≤ #(s ∩ T), p ^ #s * (1 - p) ^ (#𝒞 - #s) ≤
      2 * exp (-(p * M) / 8) := by
  grw [sum_filter_le_sum_filter_add_sum_filter (fun s _ ↦ pow_mul_pow_nonneg hp₀ hp₁ s)
    (Q := fun s ↦ #(s ∩ I) ≤ p * M / 4) (R := fun s ↦ p * M / 4 ≤ #(s ∩ T))
    (fun s _ hs ↦ (le_or_gt _ _).imp_right fun h ↦ h.le.trans (mod_cast hs)),
    sum_powerset_filter_inter hI (fun s ↦ #s ≤ p * M / 4),
    sum_powerset_filter_inter hT (fun s ↦ p * M / 4 ≤ #s),
    sum_powerset_filter_card_le_le I hp₀ hp₁, sum_powerset_filter_le_card_le T hp₀ hp₁,
    rpow_def_of_pos two_pos, ← exp_add]
  rw [two_mul (exp _)]
  gcongr <;> nlinarith [log_two_lt_d9, mul_le_mul_of_nonneg_left hM hp₀,
    mul_le_mul_of_nonneg_left hTM hp₀, mul_nonneg hp₀ (by linarith [(#T).cast_nonneg (α := ℝ)])]

end Probability

section Analysis

variable {x θ c : ℝ}

lemma le_rpow_mul_log_pow (hθ : 1 ≤ θ) (hx : 3 ≤ x) : x ≤ x ^ (2 - 1 / θ) * log x ^ 3 := by
  have h₁ : 1 ≤ log x := by
    rw [le_log_iff_exp_le (by linarith)]
    linarith [exp_one_lt_d9]
  have h₂ : x ≤ x ^ (2 - 1 / θ) := self_le_rpow_of_one_le (by linarith)
    (by linarith [(div_le_one (by linarith : (0 : ℝ) < θ)).2 hθ])
  nlinarith [one_le_pow₀ (n := 3) h₁]

lemma mul_rpow_mul_log_pow_le (hθ : 0 < θ) (hc : 0 < c)
    (hx : ((6 * θ) ^ 3 * c) ^ (2 * θ) ≤ x) (hx₀ : 0 < x) :
    c * x ^ (2 - 1 / θ) * log x ^ 3 ≤ x ^ 2 := by
  have := log_pow_three_le_mul_rpow (γ := 1 / θ) (ε := 1 / c) (by positivity) (by positivity)
    (by convert hx using 2 <;> field_simp)
  calc _ ≤ c * x ^ (2 - 1 / θ) * (1 / c * x ^ (1 / θ)) := by gcongr
    _ = x ^ (2 - 1 / θ + 1 / θ) := by
        rw [rpow_add hx₀]
        field_simp
    _ = x ^ 2 := by rw [sub_add_cancel, rpow_two]

lemma two_pow_mul_pow_mul_exp_le {N t : ℕ} {C Φ M p : ℝ} (hC : 0 ≤ C) (hNΦ : N ≤ Φ)
    (htN : t + 1 ≤ N) (hpM : p * M = 16 * (t * C + 2) * Φ) :
    2 ^ N * (exp (C * Φ) + 1) ^ t * (2 * exp (-(p * M) / 8)) ≤ exp (-Φ) := by
  have he : 2 ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
  have hN : (t : ℝ) + 1 ≤ N := by exact_mod_cast htN
  have hCΦ : 0 ≤ C * Φ := mul_nonneg hC (by linarith [t.cast_nonneg (α := ℝ)])
  calc _ ≤ exp 1 ^ N * exp (1 + C * Φ) ^ t * (exp 1 * exp (-(p * M) / 8)) := by
        gcongr
        rw [exp_add]
        nlinarith [one_le_exp hCΦ]
    _ = exp (N + t * (1 + C * Φ) + 1 - p * M / 8) := by
        rw [exp_one_pow, ← exp_nat_mul, ← exp_add, ← exp_add, ← exp_add]
        ring_nf
    _ ≤ exp (-Φ) := by
        rw [hpM]
        gcongr
        nlinarith [mul_nonneg (t.cast_nonneg (α := ℝ)) hCΦ]

lemma exp_add_mul_lt_one {N t : ℕ} {C Φ m M p : ℝ} (hC : 1 ≤ C) (hNΦ : N ≤ Φ)
    (htN : t + 1 ≤ N) (hpM : p * M = 16 * (t * C + 2) * Φ) (hMm : M ≤ m) (hp : 0 ≤ p) :
    exp (2 * p * m - 3 * p * m) + 2 ^ N * (exp (C * Φ) + 1) ^ t * (2 * exp (-(p * M) / 8)) < 1 := by
  have hΦ : 1 ≤ Φ := by linarith [(by exact_mod_cast htN : (t : ℝ) + 1 ≤ N), t.cast_nonneg (α := ℝ)]
  have hpm : 2 * p * m - 3 * p * m ≤ -Φ := by
    nlinarith [mul_le_mul_of_nonneg_left hMm hp, mul_nonneg (mul_nonneg t.cast_nonneg
      (zero_le_one.trans hC)) (zero_le_one.trans hΦ)]
  grw [two_pow_mul_pow_mul_exp_le (by linarith) hNΦ htN hpM, hpm, (by linarith : -Φ ≤ -1),
    exp_neg]
  linarith [(inv_lt_inv₀ (exp_pos 1) two_pos).2 (by linarith [exp_one_gt_d9] : (2 : ℝ) < exp 1)]

lemma rpow_mul_log_pow_le {N n A γ : ℝ} (hn : 2 ≤ n) (hA : 1 ≤ A) (hN : 1 ≤ N)
    (hNA : N ≤ A * n) (hγ₀ : 0 ≤ γ) (hγ : γ ≤ 2) :
    N ^ γ * log N ^ 3 ≤ A ^ 2 * (2 * log A + 1) ^ 3 * (n ^ γ * log n ^ 3) := by
  have h₁ : N ^ γ ≤ A ^ 2 * n ^ γ := by
    grw [hNA, mul_rpow (by linarith) (by linarith), ← rpow_natCast,
      rpow_le_rpow_of_exponent_le hA (by norm_num; linarith : γ ≤ ((2 : ℕ) : ℝ))]
  have h₂ : log N ≤ (2 * log A + 1) * log n := by
    have := log_le_log (by linarith) hNA
    rw [log_mul (by linarith) (by linarith)] at this
    nlinarith [log_nonneg hA, log_two_gt_d9, log_le_log two_pos hn]
  grw [h₁, h₂]
  · exact le_of_eq (by ring)
  · exact log_nonneg hN
  · exact pow_nonneg (log_nonneg hN) 3

end Analysis

namespace SizeRamsey

variable {N Δ t : ℕ}

noncomputable def p (Δ t N : ℕ) : ℝ := C' Δ t * N ^ (2 - 1 / θ Δ) * log N ^ 3 / N ^ 2

lemma p_nonneg : 0 ≤ p Δ t N := by
  have := C'_pos (Δ := Δ) (t := t)
  rw [p]
  positivity

lemma p_le_one (hΔ : 3 ≤ Δ) (hN : ((6 * θ Δ) ^ 3 * C' Δ t) ^ (2 * θ Δ) ≤ N)
    (hN₀ : 0 < N) : p Δ t N ≤ 1 := by
  rw [p, div_le_one (by positivity)]
  exact mul_rpow_mul_log_pow_le (by linarith [one_le_θ hΔ]) C'_pos hN (by positivity)

lemma p_mul_sq (hN : N ≠ 0) :
    p Δ t N * N ^ 2 = C' Δ t * N ^ (2 - 1 / θ Δ) * log N ^ 3 :=
  div_mul_cancel₀ _ (by positivity)

lemma p_mul_div (hN : N ≠ 0) :
    p Δ t N * (N ^ 2 / (4 * k Δ t ^ 2)) =
      16 * (t * Containers.C Δ (α Δ t) + 2) * (N ^ (2 - 1 / θ Δ) * log N ^ 3) := by
  have : (k Δ t : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by grind [two_le_k])
  rw [← mul_div_assoc, p_mul_sq hN, C']
  field_simp
  ring

end SizeRamsey

section RandomCliqueGraph

variable {N n Δ t : ℕ} {𝒞 : Finset (Finset (Fin N))}

lemma exists_containers (hΔ : 3 ≤ Δ) (ht : 1 ≤ t) (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] (hH : H.maxDegree ≤ Δ) (hN : Containers.C Δ (α Δ t) * n ≤ N) :
    ∃ 𝒳 : Finset (SimpleGraph (Fin N)),
      #𝒳 ≤ exp (Containers.C Δ (α Δ t) * (N ^ (2 - 1 / θ Δ) * log N ^ 3)) ∧
      (∀ G : SimpleGraph (Fin N),
        (H.induce ((H.smallRegularPart Δ (Δ + 1))ᶜ : Set (Fin n))).Free G → ∃ X ∈ 𝒳, G ≤ X) ∧
      ∃ X' : SimpleGraph (Fin N) → SimpleGraph (Fin N), ∀ X ∈ 𝒳, (X' X).CliqueFree (Δ + 1) ∧
        (X.edgeSet \ (X' X).edgeSet).ncard ≤ α Δ t * N ^ 2 := by
  have hdeg (x) : (H.induce ((H.smallRegularPart Δ (Δ + 1))ᶜ : Set (Fin n))).degree x ≤ Δ :=
    ((SimpleGraph.Copy.induce H _).degree_le x).trans ((H.degree_le_maxDegree _).trans hH)
  have hcard : Containers.C Δ (α Δ t) * Fintype.card ((H.smallRegularPart Δ (Δ + 1))ᶜ : Set (Fin n))
      ≤ Fintype.card (Fin N) := by
    grw [Fintype.card_fin, ← hN, Fintype.card_subtype_le, Fintype.card_fin]
    linarith [Containers.one_le_C Δ (α Δ t)]
  obtain ⟨𝒳, h𝒳card, h𝒳, hX⟩ := SimpleGraph.exists_containers_of_degree_le (V := Fin N)
    (by grind) (α_pos ht) (one_le_θ hΔ) hdeg (SimpleGraph.nonempty_hom_top_of_degree_le hdeg).some
    (fun s hs ↦ SimpleGraph.card_filter_mem_edgeSet_induce_compl_le_of_three_le hΔ
      (fun x ↦ (H.degree_le_maxDegree x).trans hH) s hs) hcard
  choose! X' _ hX'free hX'card using hX
  refine ⟨𝒳, by simpa [mul_assoc] using h𝒳card, h𝒳, X', ?_⟩
  intro X hX
  refine ⟨by simpa only [Fintype.card_fin] using
    SimpleGraph.cliqueFree_iff_top_free.mpr (hX'free X hX), ?_⟩
  grw [hX'card X hX, Fintype.card_fin, (by exact_mod_cast Nat.choose_le_pow N 2 :
    (N.choose 2 : ℝ) ≤ N ^ 2)]
  exact (α_pos ht).le

lemma ncard_edgeSet_cliqueUnion_le_of_card_le {κ : ℕ}
    (h𝒞 : (⊤ : SimpleGraph (Fin N)).IsCliqueDecomposition κ 𝒞) (hκ : 2 ≤ κ)
    {s : Finset (Finset (Fin N))} (hs : s ⊆ 𝒞) {p : ℝ} (hp : 0 ≤ p) (hsp : #s ≤ 3 * p * #𝒞) :
    (cliqueUnion s).edgeSet.ncard ≤ 3 * κ ^ 2 * (p * N ^ 2) := by
  grw [ncard_edgeSet_cliqueUnion_le fun Q hQ ↦ card_eq_of_isCliqueDecomposition h𝒞 (hs hQ)]
  push_cast
  grw [hsp, card_le_sq h𝒞 hκ]
  exact le_of_eq (by push_cast; ring)

lemma sum_powerset_filter_card_inter_le_card_inter_le {κ : ℕ}
    (h𝒞 : (⊤ : SimpleGraph (Fin N)).IsCliqueDecomposition κ 𝒞) {r : ℕ} (hr : r < κ)
    {W : Finset (Fin N)} (hW : N ≤ #W + t * n) (hN : 2 * κ * t * n ≤ N) (hN₂ : 2 ≤ N)
    {R : SimpleGraph (Fin N)} [DecidableRel R.Adj]
    (hR : R.edgeSet.ncard ≤ 1 / (64 * κ ^ 2) * (N : ℝ) ^ 2) {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    ∑ s ∈ 𝒞.powerset with #(s ∩ {Q ∈ 𝒞 | r ≤ #(Q ∩ W)}) ≤
        #(s ∩ {Q ∈ 𝒞 | ∃ x ∈ Q, ∃ y ∈ Q, R.Adj x y}), p ^ #s * (1 - p) ^ (#𝒞 - #s) ≤
      2 * exp (-(p * (N ^ 2 / (4 * κ ^ 2))) / 8) := by
  apply sum_powerset_filter_card_inter_le_le hp₀ hp₁ (filter_subset _ _) (filter_subset _ _)
    (le_card_filter_le_card_inter h𝒞 hr hW hN hN₂)
  grw [card_filter_exists_adj_le h𝒞, hR]
  exact le_of_eq (by field_simp; ring)

lemma card_product_piFinset_le [DecidableEq (SimpleGraph (Fin N))]
    (𝒳 : Finset (SimpleGraph (Fin N))) :
    (#(({W | N ≤ #W + t * n} : Finset (Finset (Fin N))) ×ˢ
      Fintype.piFinset fun _ : Fin t ↦ insert ⊥ 𝒳) : ℝ) ≤ 2 ^ N * (#𝒳 + 1) ^ t := by
  rw [card_product, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
  push_cast
  grw [card_filter_le, card_insert_le]
  simp

lemma exists_subset_card_lt_forall_card_inter_lt (hΔ : 3 ≤ Δ) (ht : 2 ≤ t)
    (hn : 1 ≤ n) (hN : k Δ t * K Δ t * n ≤ N)
    (h𝒞 : (⊤ : SimpleGraph (Fin N)).IsCliqueDecomposition (k Δ t) 𝒞)
    [DecidableEq (SimpleGraph (Fin N))] [∀ R : SimpleGraph (Fin N), DecidableRel R.Adj]
    {𝒳 : Finset (SimpleGraph (Fin N))}
    (h𝒳 : #𝒳 ≤ exp (Containers.C Δ (α Δ t) * (N ^ (2 - 1 / θ Δ) * log N ^ 3)))
    {X' : SimpleGraph (Fin N) → SimpleGraph (Fin N)}
    (hX' : ∀ X ∈ 𝒳, (X.edgeSet \ (X' X).edgeSet).ncard ≤ α Δ t * N ^ 2) :
    ∃ s ⊆ 𝒞, #s < 3 * p Δ t N * #𝒞 ∧ ∀ W : Finset (Fin N), N ≤ #W + t * n →
      ∀ Xs ∈ Fintype.piFinset fun _ : Fin t ↦ insert ⊥ 𝒳,
        #(s ∩ {Q ∈ 𝒞 | ∃ x ∈ Q, ∃ y ∈ Q, (⨆ i, Xs i \ X' (Xs i)).Adj x y}) <
          #(s ∩ {Q ∈ 𝒞 | ramseyBound t (Δ + 2) ≤ #(Q ∩ W)}) := by
  classical
  obtain ⟨hN₁, hN₂, -, hN₄⟩ := le_of_k_mul_K_mul_le hn hN
  have hr : ramseyBound t (Δ + 2) < k Δ t :=
    (Nat.exists_infinite_primes (ramseyBound t (Δ + 2) + 1)).choose_spec.1
  have hp₁ := p_le_one hΔ hN₄ (by grind)
  refine (exists_subset_forall_not_of_sum_le p_nonneg hp₁
    (fun s ↦ 3 * p Δ t N * #𝒞 ≤ #s)
    (({W | N ≤ #W + t * n} : Finset (Finset (Fin N))) ×ˢ
      Fintype.piFinset fun _ : Fin t ↦ insert ⊥ 𝒳)
    (fun (W, Xs) s ↦ #(s ∩ {Q ∈ 𝒞 | ramseyBound t (Δ + 2) ≤ #(Q ∩ W)}) ≤
      #(s ∩ {Q ∈ 𝒞 | ∃ x ∈ Q, ∃ y ∈ Q, (⨆ j, Xs j \ X' (Xs j)).Adj x y}))
    (sum_powerset_filter_le_card_le 𝒞 p_nonneg hp₁ _)
    (b := 2 * exp (-(p Δ t N * (N ^ 2 / (4 * k Δ t ^ 2))) / 8)) ?_ ?_).imp ?_
  · rintro ⟨W, Xs⟩ hi
    rw [mem_product, mem_filter] at hi
    obtain ⟨⟨-, hW⟩, hXs⟩ := hi
    refine sum_powerset_filter_card_inter_le_card_inter_le h𝒞 hr hW hN₂ (by grind) ?_ p_nonneg hp₁
    grw [ncard_edgeSet_iSup_sdiff_le (by positivity [α_pos (Δ := Δ) (t := t) (by grind)]) hX' hXs,
      ← mul_assoc, t_mul_α (by grind)]
  · grw [card_product_piFinset_le, h𝒳]
    exact exp_add_mul_lt_one (Containers.one_le_C _ _)
      (le_rpow_mul_log_pow (one_le_θ hΔ) (by exact_mod_cast (by grind : 3 ≤ N))) (by grind)
      (p_mul_div (by grind))
      ((le_card_filter_le_card_inter h𝒞 hr (W := univ) (by simp) hN₂ (by grind)).trans
        (by exact_mod_cast card_filter_le _ _)) p_nonneg
  · rintro s ⟨hs, hsP, hsE⟩
    refine ⟨hs, not_le.1 hsP, ?_⟩
    intro W hW Xs hXs
    exact not_le.1 (hsE (W, Xs) (by simp [hW, hXs]))

lemma exists_ncard_edgeSet_cliqueUnion_le (hΔ : 3 ≤ Δ) (ht : 2 ≤ t)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (hH : H.maxDegree ≤ Δ) (hn : 1 ≤ n)
    (hN : k Δ t * K Δ t * n ≤ N)
    (h𝒞 : (⊤ : SimpleGraph (Fin N)).IsCliqueDecomposition (k Δ t) 𝒞) :
    ∃ s : Finset (Finset (Fin N)), (cliqueUnion s).edgeSet.ncard ≤
        3 * k Δ t ^ 2 * C' Δ t * N ^ (2 - 1 / θ Δ) * log N ^ 3 ∧
      ∀ χ : (cliqueUnion s).EdgeLabeling (Fin t), ∃ i, H ⊑ χ.labelGraph i := by
  classical
  obtain ⟨hN₁, -, hN₃, -⟩ := le_of_k_mul_K_mul_le hn hN
  obtain ⟨𝒳, h𝒳card, h𝒳, X', hX'⟩ := exists_containers hΔ (by grind) H hH hN₃
  choose hX'free hX'card using hX'
  obtain ⟨s, hs𝒞, hs, hsW⟩ :=
    exists_subset_card_lt_forall_card_inter_lt hΔ ht hn hN h𝒞 h𝒳card hX'card
  refine ⟨s, ?_, ?_⟩
  · grw [ncard_edgeSet_cliqueUnion_le_of_card_le h𝒞 two_le_k hs𝒞 p_nonneg hs.le,
      p_mul_sq (by grind)]
    exact le_of_eq (by ring)
  · intro χ
    by_contra hχ
    obtain ⟨W, hW, Xs, hXs, hfree⟩ :=
      exists_cliqueFree_restrict_sdiff (by grind) H X' h𝒳 hX'free χ (not_exists.1 hχ)
    exact (card_inter_filter_le_card_inter_filter hfree).not_gt (hsW W hW Xs hXs)

end RandomCliqueGraph

section Final

variable {n Δ t : ℕ}

lemma size_bound (hΔ : 3 ≤ Δ) (hn : 2 ≤ n) {N : ℕ} (hN : 1 ≤ N)
    (hNA : N ≤ (k Δ t ^ 2 * K Δ t + 1) * n) :
    3 * k Δ t ^ 2 * C' Δ t * (N : ℝ) ^ (2 - 1 / θ Δ) * log N ^ 3 ≤
      C₁ Δ t * n ^ (2 - 1 / θ Δ) * log n ^ 3 := by
  have hθ := one_le_θ hΔ
  rw [C₁, mul_assoc (3 * (k Δ t : ℝ) ^ 2 * C' Δ t)]
  grw [rpow_mul_log_pow_le (n := n) (A := k Δ t ^ 2 * K Δ t + 1) (by exact_mod_cast hn)
    (le_add_of_nonneg_left (by positivity)) (by exact_mod_cast hN)
    (by exact_mod_cast hNA)
    (sub_nonneg.2 ((div_le_one_of_le₀ hθ (by linarith)).trans one_le_two))
    (sub_le_self _ (one_div_nonneg.2 (by linarith)))]
  · exact le_of_eq (by ring)
  · positivity [C'_pos (Δ := Δ) (t := t)]

lemma prime_k : (k Δ t).Prime :=
  (Nat.exists_infinite_primes (ramseyBound t (Δ + 2) + 1)).choose_spec.2

theorem size_host (hΔ : 3 ≤ Δ) (ht : 2 ≤ t) (hn : 2 ≤ n)
    (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (hH : H.maxDegree ≤ Δ) :
    ∃ (N : ℕ) (G : SimpleGraph (Fin N)), G.edgeSet.ncard ≤
        C₁ Δ t * n ^ (2 - 1 / θ Δ) * log n ^ 3 ∧
      ∀ χ : G.EdgeLabeling (Fin t), ∃ i, H ⊑ χ.labelGraph i := by
  have hK : 0 < K Δ t := by unfold K; omega
  have hk := (prime_k (Δ := Δ) (t := t)).pos
  have hL : 1 ≤ k Δ t * K Δ t * n := Nat.one_le_iff_ne_zero.mpr (by positivity)
  obtain ⟨N, hN, hub, 𝒞, h𝒞⟩ := SimpleGraph.exists_affine_blocks _ _ prime_k hL
  obtain ⟨s, hs, hχ⟩ := exists_ncard_edgeSet_cliqueUnion_le hΔ ht H hH (by omega) hN h𝒞
  refine ⟨N, cliqueUnion s, hs.trans (size_bound hΔ hn (hL.trans hN) ?_), hχ⟩
  apply hub.trans
  rw [add_mul, one_mul]
  exact le_add_right (le_of_eq (by ring))

end Final

/- For maximum degree three, θ is two. The remaining factor is a fixed
   constant times the cube of the logarithm, absorbed by any positive
   increase in the exponent. -/

lemma absorb_log (C δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      C * (n : ℝ) ^ (3 / 2 : ℝ) * log n ^ 3 ≤ (n : ℝ) ^ (3 / 2 + δ) := by
  let D := max C 1
  have hD : 0 < D := lt_of_lt_of_le one_pos (le_max_right _ _)
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
      (((6 / δ) ^ 3 / (1 / D)) ^ (2 / δ))] with n hn hN
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hl := log_pow_three_le_mul_rpow hd (one_div_pos.mpr hD) hN
  have hlog := log_nonneg hn'
  calc
    _ ≤ D * (n : ℝ) ^ (3 / 2 : ℝ) * ((1 / D) * (n : ℝ) ^ δ) := by
      apply mul_le_mul _ hl (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ = _ := by rw [rpow_add hn0]; field_simp

end BddDegreeSizeRamseyViaContainers
end

open SimpleGraph BddDegreeSizeRamseyViaContainers

theorem OMA.R_Erdos559_erdos_559_variants_draganic_petrova_R3.H1_proof : OMA.R_Erdos559_erdos_559_variants_draganic_petrova_R3.H1 := by
  classical
  intro δ hd
  filter_upwards [Filter.eventually_ge_atTop (2 : ℕ), absorb_log (C₁ 3 2) δ hd] with n hn ha
  intro V _ H hV hreg
  let e := Fintype.equivFinOfCardEq hV
  let G := H.map e
  have hIso : H ≃g G := SimpleGraph.Iso.map e H
  have hG : G.maxDegree ≤ 3 := by
    rw [← hIso.maxDegree_eq]
    exact H.maxDegree_le_of_forall_degree_le 3 fun v => (hreg.degree_eq v).le
  obtain ⟨m, F, hb, hF⟩ := size_host (le_refl 3) (le_refl 2) hn G hG
  have he : 2 - 1 / SizeRamsey.θ 3 = (3 / 2 : ℝ) := by norm_num [SizeRamsey.θ]
  rw [he] at hb
  refine ⟨m, F, hb.trans ha, ?_⟩
  intro R _
  -- Only edges of F are labelled, so the second colour lies in F \ R.
  let χ : F.EdgeLabeling (Fin 2) := fun a => if a.val ∈ R.edgeSet then 0 else 1
  obtain ⟨i, hi⟩ := hF χ
  have hcopy : H ⊑ χ.labelGraph i := (isContained_congr_left hIso).mpr hi
  fin_cases i
  · left
    apply hcopy.mono_right
    intro x y h
    obtain ⟨hxy, hχ⟩ := (EdgeLabeling.labelGraph_adj x y).mp h
    simpa [χ] using hχ
  · right
    apply hcopy.mono_right
    intro x y h
    obtain ⟨hxy, hχ⟩ := (EdgeLabeling.labelGraph_adj x y).mp h
    exact ⟨hxy, by simpa [χ] using hχ⟩

end PartH1

theorem OMA.solution : type_of% @Erdos559.erdos_559.variants.draganic_petrova :=
  OMA.R_Erdos559_erdos_559_variants_draganic_petrova_R3.main OMA.R_Erdos559_erdos_559_variants_draganic_petrova_R3.H1_proof OMA.R_Erdos559_erdos_559_variants_draganic_petrova_R3.H2_proof
