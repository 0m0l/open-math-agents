import FormalConjectures.ErdosProblems.«761»
import Mathlib

-- Reduction Erdos761.erdos_761.parts.i.R2 of Erdős Problem 761 — i
-- Builds on reductions/Erdos761.erdos_761.parts.i.R1.lean (lefttosolve main).
-- Credit: @MBimrose
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
What `main` proves: the bounded-clique statement of Erdős Problem 761 part i splits into
a k = 3 bounded-clique leaf, a k = 4 strong min-degree core leaf at clique bound 11,
and the k >= 5 bounded-clique leaves.  The k = 4 leaf is the strong chromatic core form
`H2CoreStrongAt 11`, equivalent to the k = 4 bounded-clique statement by the Paley
tournament T_11.  The large-clique part and the transfer to finite graphs are the same
as in R1.
-/

namespace OMA.R_Erdos761_erdos_761_parts_i_R2

open Erdos761
open scoped ENat

/-! ## Strong core chain for k = 4 -/


open Erdos761
open scoped ENat

/-! ## Statements -/

/-- The k = 4 bounded-clique leaf of the Erdős 761 reduction. -/
private def h2_k_four_stmt : Prop :=
  ∀ w : ℕ, ∃ m : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree w →
    (m : ℕ∞) ≤ G.chromaticNumber →
    (4 : ℕ∞) ≤ Erdos761.dichromaticNumber G

/-- Fixed-clique-bound instance of the k = 4 leaf at clique bound w. -/
private def H2K4At (w : ℕ) : Prop :=
  ∃ m : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree w →
    (m : ℕ∞) ≤ G.chromaticNumber →
    (4 : ℕ∞) ≤ Erdos761.dichromaticNumber G

/-- Minimum-degree-4 core instance of the k = 4 leaf at clique bound w. -/
private def H2Core4At (w : ℕ) : Prop :=
  ∃ m : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj],
    G.CliqueFree w →
    (∀ v : V, 4 ≤ G.degree v) →
    (m : ℕ∞) ≤ G.chromaticNumber →
    (4 : ℕ∞) ≤ Erdos761.dichromaticNumber G

/-- Strong core instance of the k = 4 leaf at clique bound w: the minimum degree
bound is m - 1 for the same witness m >= 5 as the chromatic threshold. -/
private def H2CoreStrongAt (w : ℕ) : Prop :=
  ∃ m : ℕ, 5 ≤ m ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj],
    G.CliqueFree w →
    (∀ v : V, m - 1 ≤ G.degree v) →
    (m : ℕ∞) ≤ G.chromaticNumber →
    (4 : ℕ∞) ≤ Erdos761.dichromaticNumber G

/-! ## Basic acyclicity and dicolouring API -/

section BasicAPI

variable {V : Type*}

/-- Acyclicity is monotone for subsets. -/
lemma isAcyclicOn_mono {D : Digraph V} {S T : Set V} (hST : S ⊆ T)
    (h : IsAcyclicOn D T) : IsAcyclicOn D S := by
  intro v hv
  have hlift : ∀ {a b : V},
      Relation.TransGen (fun a b : V => a ∈ S ∧ b ∈ S ∧ D.Adj a b) a b →
      Relation.TransGen (fun a b : V => a ∈ T ∧ b ∈ T ∧ D.Adj a b) a b := by
    intro a b hab
    induction hab with
    | single h' =>
      exact Relation.TransGen.single ⟨hST h'.1, hST h'.2.1, h'.2.2⟩
    | tail _ h' ih =>
      exact ih.tail ⟨hST h'.1, hST h'.2.1, h'.2.2⟩
  exact h v (hlift hv)

/-- The empty set is acyclic on any digraph. -/
lemma isAcyclicOn_empty (D : Digraph V) : IsAcyclicOn D (∅ : Set V) := by
  have hno : ∀ a b : V, ¬ Relation.TransGen
      (fun a b : V => a ∈ (∅ : Set V) ∧ b ∈ (∅ : Set V) ∧ D.Adj a b) a b := by
    intro a b hab
    induction hab with
    | single h => exact h.1
    | tail _ h _ => exact h.1
  intro v hv
  exact hno v v hv

/-- More colours cannot hurt dicolourability. -/
lemma dicolorable_mono_colors {G : SimpleGraph V} {k K : ℕ} (h : Dicolorable G k)
    (hk : k ≤ K) : Dicolorable G K := by
  classical
  intro D hD
  obtain ⟨c, hc⟩ := h D hD
  refine ⟨fun v => Fin.castLE hk (c v), ?_⟩
  intro i
  by_cases hi : ∃ j : Fin k, (Fin.castLE hk j : Fin K) = i
  · obtain ⟨j, rfl⟩ := hi
    refine isAcyclicOn_mono ?_ (hc j)
    intro v hv
    simp only [Set.mem_setOf_eq] at hv ⊢
    have hv' := congrArg Fin.val hv
    exact Fin.ext (by simpa using hv')
  · have hempty : {v : V | (Fin.castLE hk (c v) : Fin K) = i} = ∅ := by
      ext v
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro hv
      exact hi ⟨c v, hv⟩
    rw [hempty]
    exact isAcyclicOn_empty D

/-- Failure of 3-dicolourability forces dichromatic number at least 4. -/
lemma four_le_dichromaticNumber_of_not_dicolorable_three {G : SimpleGraph V}
    (h : ¬ Dicolorable G 3) : (4 : ℕ∞) ≤ dichromaticNumber G := by
  unfold dichromaticNumber
  refine le_iInf₂ ?_
  intro k hk
  by_cases hk4 : 4 ≤ k
  · exact_mod_cast hk4
  · have hk3 : k ≤ 3 := by omega
    exact absurd (dicolorable_mono_colors hk hk3) h

/-- Dichromatic number at least 4 rules out 3-dicolourability. -/
lemma not_dicolorable_three_of_four_le {G : SimpleGraph V}
    (h : (4 : ℕ∞) ≤ dichromaticNumber G) : ¬ Dicolorable G 3 := by
  intro h3
  have hle : dichromaticNumber G ≤ (3 : ℕ∞) := dichromaticNumber_le h3
  have : (4 : ℕ∞) ≤ (3 : ℕ∞) := h.trans hle
  norm_num at this

/-- Dicolourability passes to induced subgraphs. -/
lemma dicolorable_induce (G : SimpleGraph V) [Fintype V] (S : Set V) {k : ℕ}
    (h : Dicolorable G k) : Dicolorable (G.induce S) k := by
  classical
  intro D hD
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let base : V → V → Prop := fun u v => G.Adj u v ∧ e u < e v
  have hbase_or : ∀ {u v : V}, G.Adj u v → (base u v ↔ ¬ base v u) := by
    intro u v huv
    have huv_ne : u ≠ v := G.ne_of_adj huv
    have hene : e u ≠ e v := fun he => huv_ne (e.injective he)
    constructor
    · rintro ⟨_, hlt⟩ ⟨_, hlt'⟩
      exact lt_asymm hlt hlt'
    · intro hnot
      refine ⟨huv, ?_⟩
      by_contra hle
      push_neg at hle
      have hlt : e v < e u := lt_of_le_of_ne hle (Ne.symm hene)
      exact hnot ⟨huv.symm, hlt⟩
  let D' : Digraph V :=
    { Adj := fun u v =>
        if hu : u ∈ S then
          if hv : v ∈ S then D.Adj ⟨u, hu⟩ ⟨v, hv⟩
          else base u v
        else base u v }
  have hD' : D'.IsOrientation G := by
    constructor
    · intro u v huv
      by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
      · simp only [D', hu, hv, dif_pos] at huv
        exact hD.1 ⟨u, hu⟩ ⟨v, hv⟩ huv
      · simp only [D', hu, hv, dif_pos, dif_neg, not_false_eq_true] at huv
        exact huv.1
      · simp only [D', hu, hv, dif_pos, dif_neg, not_false_eq_true] at huv
        exact huv.1
      · simp only [D', hu, hv, dif_pos, dif_neg, not_false_eq_true] at huv
        exact huv.1
    · intro u v huv
      by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
      · simp only [D', hu, hv, dif_pos]
        exact hD.2 ⟨u, hu⟩ ⟨v, hv⟩ huv
      · have hb := hbase_or huv
        simpa [D', hu, hv] using hb
      · have hb := hbase_or huv
        simpa [D', hu, hv] using hb
      · have hb := hbase_or huv
        simpa [D', hu, hv] using hb
  obtain ⟨c, hc⟩ := h D' hD'
  refine ⟨fun x : S => c x.1, ?_⟩
  intro i x hx
  have hrel : ∀ {a b : S},
      (a ∈ {x : S | c x.1 = i} ∧ b ∈ {x : S | c x.1 = i} ∧ D.Adj a b) →
      (a.1 ∈ {x : V | c x = i} ∧ b.1 ∈ {x : V | c x = i} ∧ D'.Adj a.1 b.1) := by
    intro a b hab
    refine ⟨hab.1, hab.2.1, ?_⟩
    have ha : a.1 ∈ S := a.2
    have hb : b.1 ∈ S := b.2
    simp only [D', ha, hb, dif_pos]
    exact hab.2.2
  have hlift : ∀ {a b : S},
      Relation.TransGen (fun a b : S =>
        a ∈ {x : S | c x.1 = i} ∧ b ∈ {x : S | c x.1 = i} ∧ D.Adj a b) a b →
      Relation.TransGen (fun a b : V =>
        a ∈ {x : V | c x = i} ∧ b ∈ {x : V | c x = i} ∧ D'.Adj a b) a.1 b.1 := by
    intro a b hab
    induction hab with
    | single h' => exact Relation.TransGen.single (hrel h')
    | tail _ h' ih => exact ih.tail (hrel h')
  exact hc i x.1 (hlift hx)

/-- The dichromatic lower bound passes from an induced subgraph back to the host. -/
lemma four_le_dichromaticNumber_of_induce (G : SimpleGraph V) [Fintype V] (S : Set V)
    (hS : (4 : ℕ∞) ≤ dichromaticNumber (G.induce S)) :
    (4 : ℕ∞) ≤ dichromaticNumber G := by
  apply four_le_dichromaticNumber_of_not_dicolorable_three
  intro hG3
  have hH3 : Dicolorable (G.induce S) 3 := dicolorable_induce G S hG3
  exact (not_dicolorable_three_of_four_le hS) hH3

end BasicAPI

/-! ## Transfer across a finite equivalence (adapted from R1) -/

section ComapTransfer

/-- Dicolourability passes through a finite relabelling. -/
lemma dicolorable_comap {V W : Type*} (G : SimpleGraph V) (e : W ≃ V) {j : ℕ}
    (h : Erdos761.Dicolorable G j) : Erdos761.Dicolorable (G.comap e) j := by
  intro D' hD'
  let D : Digraph V := ⟨fun u v => D'.Adj (e.symm u) (e.symm v)⟩
  have hD : D.IsOrientation G := by
    constructor
    · intro u v huv
      have huv' : (G.comap e).Adj (e.symm u) (e.symm v) :=
        (hD'.1 _ _ huv)
      simpa [D, SimpleGraph.comap_adj] using huv'
    · intro u v huv
      have huv' : (G.comap e).Adj (e.symm u) (e.symm v) := by
        simpa [SimpleGraph.comap_adj, e.apply_symm_apply] using huv
      have hiff := hD'.2 (e.symm u) (e.symm v) huv'
      simpa [D] using hiff
  obtain ⟨c, hc⟩ := h D hD
  refine ⟨fun x => c (e x), fun i x hx => ?_⟩
  let R' : W → W → Prop := fun a b =>
    a ∈ {v | c (e v) = i} ∧ b ∈ {v | c (e v) = i} ∧ D'.Adj a b
  let R : V → V → Prop := fun u v =>
    u ∈ {v | c v = i} ∧ v ∈ {v | c v = i} ∧ D.Adj u v
  have hstep : R' ≤ Function.onFun R e := by
    intro a b hab
    refine ⟨hab.1, hab.2.1, ?_⟩
    show D'.Adj (e.symm (e a)) (e.symm (e b))
    simpa using hab.2.2
  have hpath : Relation.TransGen R (e x) (e x) :=
    (Relation.TransGen.lift (r := R') (p := R) e hstep) x x hx
  exact hc i (e x) hpath

/-- The dichromatic number of an isomorphic copy is a lower bound. -/
lemma dichromatic_of_comap {V W : Type*} (G : SimpleGraph V) (e : W ≃ V) {k : ℕ}
    (h : (k : ℕ∞) ≤ Erdos761.dichromaticNumber (G.comap e)) :
    (k : ℕ∞) ≤ Erdos761.dichromaticNumber G := by
  unfold Erdos761.dichromaticNumber at h ⊢
  exact le_iInf₂ fun j hj => h.trans (iInf₂_le j (dicolorable_comap G e hj))

end ComapTransfer

/-! ## Clique-freeness under induced subgraphs -/

section CliqueBoundAPI

/-- Clique-freeness is inherited by induced subgraphs. -/
lemma cliqueFree_induce {V : Type*} {G : SimpleGraph V} {w : ℕ}
    (hG : G.CliqueFree w) (S : Set V) : (G.induce S).CliqueFree w := by
  intro t ht
  have ht' : G.IsNClique w (t.map (Function.Embedding.subtype _)) :=
    (SimpleGraph.isNClique_induce_iff S t w).mp ht
  exact hG _ ht'

end CliqueBoundAPI

/-! ## Chromatic core: minimum degree at least 4 -/

section ChromaticCore

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A graph with chromatic number at least m >= 5 stays m-chromatic after deleting a
vertex of degree at most 3. -/
private noncomputable def extendColoring_delete_vertex
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : V) (hv : v ∈ S)
    (hdeg : (G.induce (S : Set V)).degree ⟨v, by simpa using hv⟩ ≤ 3)
    (k : ℕ)
    (C : (G.induce ((S.erase v : Finset V) : Set V)).Coloring (Fin k)) :
    (G.induce (S : Set V)).Coloring (Fin (max k 4)) := by
  classical
  let H := G.induce (S : Set V)
  let H' := G.induce ((S.erase v : Finset V) : Set V)
  let K := max k 4
  let embed : Fin k → Fin K := Fin.castLE (le_max_left k 4)
  let colorOld (x : ↥(S : Set V)) (hxv : (x : V) ≠ v) : Fin K :=
    embed (C ⟨x.1, by
      have hxS : x.1 ∈ S := by simpa using x.2
      exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hxv, hxS⟩)⟩)
  let vv : ↥(S : Set V) := ⟨v, by simpa using hv⟩
  let zeroK : Fin K := ⟨0, lt_of_lt_of_le (by norm_num) (le_max_right k 4)⟩
  let neighborColor (y : ↥(S : Set V)) : Fin K :=
    if hy : (y : V) ≠ v then colorOld y hy else zeroK
  let used : Finset (Fin K) := (H.neighborFinset vv).image neighborColor
  have hused_card : used.card ≤ 3 := by
    calc
      used.card ≤ (H.neighborFinset vv).card := Finset.card_image_le
      _ = H.degree vv := rfl
      _ ≤ 3 := hdeg
  have hKpos : 3 < K := lt_of_lt_of_le (by norm_num) (le_max_right k 4)
  have hused_ne_univ : used ≠ Finset.univ := by
    intro h
    have hc : used.card = K := by
      rw [h, Finset.card_univ, Fintype.card_fin]
    omega
  have hex : ∃ c : Fin K, c ∉ used := by
    by_contra h
    push_neg at h
    exact hused_ne_univ (Finset.eq_univ_iff_forall.mpr h)
  let c0 : Fin K := Classical.choose hex
  have hc0 : c0 ∉ used := Classical.choose_spec hex
  let color : ↥(S : Set V) → Fin K := fun x =>
    if hxv : (x : V) = v then c0 else colorOld x hxv
  refine SimpleGraph.Coloring.mk color ?_
  intro a b hab
  by_cases ha : (a : V) = v
  · by_cases hb : (b : V) = v
    · have hab_eq : a = b := Subtype.ext (by rw [ha, hb])
      exact absurd hab_eq (H.ne_of_adj hab)
    · have hcolor_a : color a = c0 := by simp [color, ha]
      have hcolor_b : color b = colorOld b hb := by simp [color, hb]
      rw [hcolor_a, hcolor_b]
      intro heq
      have hmem : neighborColor b ∈ used := by
        apply Finset.mem_image.mpr
        refine ⟨b, ?_, rfl⟩
        rw [SimpleGraph.mem_neighborFinset]
        have ha_eq : a = vv := Subtype.ext ha
        rw [← ha_eq]
        exact hab
      have hnb : neighborColor b = colorOld b hb := by simp [neighborColor, hb]
      exact hc0 (by simpa [hnb, heq] using hmem)
  · by_cases hb : (b : V) = v
    · have hcolor_a : color a = colorOld a ha := by simp [color, ha]
      have hcolor_b : color b = c0 := by simp [color, hb]
      rw [hcolor_a, hcolor_b]
      intro heq
      have hmem : neighborColor a ∈ used := by
        apply Finset.mem_image.mpr
        refine ⟨a, ?_, rfl⟩
        rw [SimpleGraph.mem_neighborFinset]
        change G.Adj (vv : V) (a : V)
        have hb_eq : b = vv := Subtype.ext hb
        simpa [hb_eq] using hab.symm
      have hna : neighborColor a = colorOld a ha := by simp [neighborColor, ha]
      exact hc0 (by simpa [hna, heq] using hmem)
    · have hcolor_a : color a = colorOld a ha := by simp [color, ha]
      have hcolor_b : color b = colorOld b hb := by simp [color, hb]
      rw [hcolor_a, hcolor_b]
      let x : ↥((S.erase v : Finset V) : Set V) :=
        ⟨a.1, by
          have haS : a.1 ∈ S := by simpa using a.2
          exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨ha, haS⟩)⟩
      let y : ↥((S.erase v : Finset V) : Set V) :=
        ⟨b.1, by
          have hbS : b.1 ∈ S := by simpa using b.2
          exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hb, hbS⟩)⟩
      change embed (C x) ≠ embed (C y)
      intro heq
      have hval : (C x).1 = (C y).1 := by
        have h' := congrArg Fin.val heq
        simpa [embed] using h'
      have hCeq : C x = C y := Fin.ext hval
      have hxy : H'.Adj x y := by
        show G.Adj x.1 y.1
        exact hab
      exact C.valid hxy hCeq

/-- Deleting a vertex of degree at most 3 preserves chromatic number at least m >= 5. -/
lemma le_chromaticNumber_erase_of_degree_le_three
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : V) (hv : v ∈ S)
    (hdeg : (G.induce (S : Set V)).degree ⟨v, by simpa using hv⟩ ≤ 3)
    {m : ℕ} (hm5 : 5 ≤ m)
    (hχ : (m : ℕ∞) ≤ (G.induce (S : Set V)).chromaticNumber) :
    (m : ℕ∞) ≤ (G.induce ((S.erase v : Finset V) : Set V)).chromaticNumber := by
  classical
  rw [SimpleGraph.le_chromaticNumber_iff_colorable] at hχ ⊢
  intro k hk
  obtain ⟨C⟩ := hk
  have hCext := extendColoring_delete_vertex G S v hv hdeg k C
  have hmk : m ≤ max k 4 := hχ (max k 4) ⟨hCext⟩
  by_cases hk4 : 4 ≤ k
  · have hmax : max k 4 = k := max_eq_left hk4
    omega
  · have hmax : max k 4 = 4 := max_eq_right (by omega)
    omega

/-- Every finite graph with chromatic number at least m >= 5 contains an induced subgraph
of minimum degree at least 4 and chromatic number at least m. -/
lemma exists_minDegree_four_core
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) (hm5 : 5 ≤ m) :
    ∀ (S : Finset V),
      (m : ℕ∞) ≤ (G.induce (S : Set V)).chromaticNumber →
      ∃ T : Finset V, T ⊆ S ∧
        (m : ℕ∞) ≤ (G.induce (T : Set V)).chromaticNumber ∧
        ∀ v : ↥(T : Set V), 4 ≤ (G.induce (T : Set V)).degree v := by
  classical
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hχ
    by_cases hbad : ∃ v : ↥(S : Set V), (G.induce (S : Set V)).degree v ≤ 3
    · obtain ⟨vv, hdeg⟩ := hbad
      have hv : vv.1 ∈ S := by simpa using vv.2
      let S' := S.erase vv.1
      have hχ' : (m : ℕ∞) ≤ (G.induce (S' : Set V)).chromaticNumber := by
        apply le_chromaticNumber_erase_of_degree_le_three G S vv.1 hv
        · simpa using hdeg
        · exact hm5
        · exact hχ
      have hsub : S' ⊂ S := Finset.erase_ssubset hv
      obtain ⟨T, hTS', hχT, hmin⟩ := ih S' hsub hχ'
      exact ⟨T, hTS'.trans (Finset.erase_subset vv.1 S), hχT, hmin⟩
    · push_neg at hbad
      refine ⟨S, Finset.Subset.refl S, hχ, ?_⟩
      intro v
      have hv := hbad v
      omega

end ChromaticCore

/-! ## Equivalence of fixed-clique and minimum-degree-4 core forms -/

section CoreEquivalence

/-- The minimum-degree-4 core form at bound w implies the fixed-clique form at bound w. -/
theorem h2_k_four_of_core_at (w : ℕ) (h : H2Core4At w) : H2K4At w := by
  classical
  obtain ⟨m0, hm0⟩ := h
  refine ⟨max m0 5, fun n G hfree hχ => ?_⟩
  let S0 : Finset (Fin n) := Finset.univ
  have hχH : ((max m0 5 : ℕ) : ℕ∞) ≤
      (G.induce (S0 : Set (Fin n))).chromaticNumber := by
    have hle : G.chromaticNumber ≤ (G.induce (S0 : Set (Fin n))).chromaticNumber :=
      SimpleGraph.chromaticNumber_mono_of_hom
        ⟨fun v => ⟨v, by simp [S0]⟩, by intro u v huv; exact huv⟩
    exact hχ.trans hle
  obtain ⟨T, -, hχT, hminT⟩ :=
    exists_minDegree_four_core (V := Fin n) (G := G) (m := max m0 5) (by omega) S0 hχH
  have hχT' : (m0 : ℕ∞) ≤ (G.induce (T : Set (Fin n))).chromaticNumber := by
    have hm0le : (m0 : ℕ∞) ≤ ((max m0 5 : ℕ) : ℕ∞) := by
      exact_mod_cast le_max_left m0 5
    exact hm0le.trans hχT
  have hfreeT : (G.induce (T : Set (Fin n))).CliqueFree w :=
    cliqueFree_induce hfree (T : Set (Fin n))
  have hδT : (4 : ℕ∞) ≤ Erdos761.dichromaticNumber (G.induce (T : Set (Fin n))) :=
    hm0 ↥(T : Set (Fin n)) (G.induce (T : Set (Fin n))) hfreeT hminT hχT'
  exact four_le_dichromaticNumber_of_induce G (T : Set (Fin n)) hδT

/-- The fixed-clique form at bound w implies the minimum-degree-4 core form at bound w. -/
theorem core_at_of_h2_k_four (w : ℕ) (h : H2K4At w) : H2Core4At w := by
  classical
  obtain ⟨m, hm⟩ := h
  refine ⟨m, fun V _ _ G _ hfree _ hχ => ?_⟩
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap e
  have hχ' : (m : ℕ∞) ≤ G'.chromaticNumber := by
    have hle : G.chromaticNumber ≤ G'.chromaticNumber :=
      SimpleGraph.chromaticNumber_mono_of_hom
        ⟨fun v => e.symm v, by intro u v huv; simpa [G', SimpleGraph.comap_adj] using huv⟩
    exact hχ.trans hle
  have hfree' : G'.CliqueFree w := by
    intro t ht
    refine hfree (t.map e.toEmbedding) ⟨?_, ?_⟩
    · intro x hx y hy hxy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
      have hab : a ≠ b := fun hab' => hxy (by simp [hab'])
      have hadj : G'.Adj a b := ht.isClique ha hb hab
      simpa [G', SimpleGraph.comap_adj] using hadj
    · rw [Finset.card_map]
      exact ht.card_eq
  have hδ' : (4 : ℕ∞) ≤ Erdos761.dichromaticNumber G' := hm _ G' hfree' hχ'
  exact dichromatic_of_comap G e hδ'

/-- For every clique bound w, the fixed-clique and minimum-degree-4 core forms are
equivalent. -/
theorem h2_at_iff_core_at (w : ℕ) : H2K4At w ↔ H2Core4At w :=
  ⟨core_at_of_h2_k_four w, h2_k_four_of_core_at w⟩

end CoreEquivalence

/-! ## Strong chromatic core: minimum degree at least m - 1 -/

section StrongChromaticCore

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Extend a coloring of H - v to H by giving v a color absent from its neighborhood.
The neighborhood uses at most m - 2 colors, while m - 1 colors are available. -/
private noncomputable def extendColoring_delete_vertex_general
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : V) (hv : v ∈ S)
    (m : ℕ) (hdeg : (G.induce (S : Set V)).degree ⟨v, by simpa using hv⟩ ≤ m - 2)
    (hm : 2 ≤ m) (k : ℕ) (hk : k ≤ m - 1)
    (C : (G.induce ((S.erase v : Finset V) : Set V)).Coloring (Fin k)) :
    (G.induce (S : Set V)).Coloring (Fin (m - 1)) := by
  classical
  let H := G.induce (S : Set V)
  let H' := G.induce ((S.erase v : Finset V) : Set V)
  let K := m - 1
  let embed : Fin k → Fin K := Fin.castLE hk
  let colorOld (x : ↥(S : Set V)) (hxv : (x : V) ≠ v) : Fin K :=
    embed (C ⟨x.1, by
      have hxS : x.1 ∈ S := by simpa using x.2
      exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hxv, hxS⟩)⟩)
  let vv : ↥(S : Set V) := ⟨v, by simpa using hv⟩
  let zeroK : Fin K := ⟨0, by dsimp [K]; omega⟩
  let neighborColor (y : ↥(S : Set V)) : Fin K :=
    if hy : (y : V) ≠ v then colorOld y hy else zeroK
  let used : Finset (Fin K) := (H.neighborFinset vv).image neighborColor
  have hused_card : used.card ≤ m - 2 := by
    calc
      used.card ≤ (H.neighborFinset vv).card := Finset.card_image_le
      _ = H.degree vv := rfl
      _ ≤ m - 2 := hdeg
  have hused_ne_univ : used ≠ Finset.univ := by
    intro h
    have hc : used.card = K := by
      rw [h, Finset.card_univ, Fintype.card_fin]
    dsimp [K] at hc
    omega
  have hex : ∃ c : Fin K, c ∉ used := by
    by_contra h
    push_neg at h
    exact hused_ne_univ (Finset.eq_univ_iff_forall.mpr h)
  let c0 : Fin K := Classical.choose hex
  have hc0 : c0 ∉ used := Classical.choose_spec hex
  let color : ↥(S : Set V) → Fin K := fun x =>
    if hxv : (x : V) = v then c0 else colorOld x hxv
  refine SimpleGraph.Coloring.mk color ?_
  intro a b hab
  by_cases ha : (a : V) = v
  · by_cases hb : (b : V) = v
    · have hab_eq : a = b := Subtype.ext (by rw [ha, hb])
      exact absurd hab_eq (H.ne_of_adj hab)
    · have hcolor_a : color a = c0 := by simp [color, ha]
      have hcolor_b : color b = colorOld b hb := by simp [color, hb]
      rw [hcolor_a, hcolor_b]
      intro heq
      have hmem : neighborColor b ∈ used := by
        apply Finset.mem_image.mpr
        refine ⟨b, ?_, rfl⟩
        rw [SimpleGraph.mem_neighborFinset]
        have ha_eq : a = vv := Subtype.ext ha
        rw [← ha_eq]
        exact hab
      have hnb : neighborColor b = colorOld b hb := by simp [neighborColor, hb]
      exact hc0 (by simpa [hnb, heq] using hmem)
  · by_cases hb : (b : V) = v
    · have hcolor_a : color a = colorOld a ha := by simp [color, ha]
      have hcolor_b : color b = c0 := by simp [color, hb]
      rw [hcolor_a, hcolor_b]
      intro heq
      have hmem : neighborColor a ∈ used := by
        apply Finset.mem_image.mpr
        refine ⟨a, ?_, rfl⟩
        rw [SimpleGraph.mem_neighborFinset]
        change G.Adj (vv : V) (a : V)
        have hb_eq : b = vv := Subtype.ext hb
        simpa [hb_eq] using hab.symm
      have hna : neighborColor a = colorOld a ha := by simp [neighborColor, ha]
      exact hc0 (by simpa [hna, heq] using hmem)
    · have hcolor_a : color a = colorOld a ha := by simp [color, ha]
      have hcolor_b : color b = colorOld b hb := by simp [color, hb]
      rw [hcolor_a, hcolor_b]
      let x : ↥((S.erase v : Finset V) : Set V) :=
        ⟨a.1, by
          have haS : a.1 ∈ S := by simpa using a.2
          exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨ha, haS⟩)⟩
      let y : ↥((S.erase v : Finset V) : Set V) :=
        ⟨b.1, by
          have hbS : b.1 ∈ S := by simpa using b.2
          exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hb, hbS⟩)⟩
      change embed (C x) ≠ embed (C y)
      intro heq
      have hval : (C x).1 = (C y).1 := by
        have h' := congrArg Fin.val heq
        simpa [embed] using h'
      have hCeq : C x = C y := Fin.ext hval
      have hxy : H'.Adj x y := by
        show G.Adj x.1 y.1
        exact hab
      exact C.valid hxy hCeq

/-- Deleting a vertex of degree at most m - 2 preserves chromatic number at least m. -/
lemma le_chromaticNumber_erase_of_degree_le
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : V) (hv : v ∈ S)
    (m : ℕ) (hdeg : (G.induce (S : Set V)).degree ⟨v, by simpa using hv⟩ ≤ m - 2)
    (hm : 2 ≤ m)
    (hχ : (m : ℕ∞) ≤ (G.induce (S : Set V)).chromaticNumber) :
    (m : ℕ∞) ≤ (G.induce ((S.erase v : Finset V) : Set V)).chromaticNumber := by
  classical
  rw [SimpleGraph.le_chromaticNumber_iff_colorable] at hχ ⊢
  intro k hk
  by_cases hkm : m ≤ k
  · exact hkm
  · have hk_le : k ≤ m - 1 := by omega
    obtain ⟨C⟩ := hk
    have hCext := extendColoring_delete_vertex_general G S v hv m hdeg hm k hk_le C
    have hcontra : m ≤ m - 1 := hχ (m - 1) ⟨hCext⟩
    omega

/-- Every finite graph with chromatic number at least m contains an induced subgraph of
chromatic number at least m and minimum degree at least m - 1. -/
lemma exists_minDegree_ge_core
    (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) (hm : 2 ≤ m) :
    ∀ (S : Finset V),
      (m : ℕ∞) ≤ (G.induce (S : Set V)).chromaticNumber →
      ∃ T : Finset V, T ⊆ S ∧
        (m : ℕ∞) ≤ (G.induce (T : Set V)).chromaticNumber ∧
        ∀ v : ↥(T : Set V), m - 1 ≤ (G.induce (T : Set V)).degree v := by
  classical
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hχ
    by_cases hbad : ∃ v : ↥(S : Set V), (G.induce (S : Set V)).degree v ≤ m - 2
    · obtain ⟨vv, hdeg⟩ := hbad
      have hv : vv.1 ∈ S := by simpa using vv.2
      let S' := S.erase vv.1
      have hχ' : (m : ℕ∞) ≤ (G.induce (S' : Set V)).chromaticNumber := by
        apply le_chromaticNumber_erase_of_degree_le G S vv.1 hv m
        · simpa using hdeg
        · exact hm
        · exact hχ
      have hsub : S' ⊂ S := Finset.erase_ssubset hv
      obtain ⟨T, hTS', hχT, hmin⟩ := ih S' hsub hχ'
      exact ⟨T, hTS'.trans (Finset.erase_subset vv.1 S), hχT, hmin⟩
    · push_neg at hbad
      refine ⟨S, Finset.Subset.refl S, hχ, ?_⟩
      intro v
      have hv := hbad v
      omega

end StrongChromaticCore

/-! ## Strong core formulation -/

section StrongCoreEquivalence

/-- The fixed-clique statement at bound w implies the strong core statement at bound w. -/
theorem coreStrong_of_at (w : ℕ) (h : H2K4At w) : H2CoreStrongAt w := by
  classical
  obtain ⟨m0, hm0⟩ := h
  refine ⟨max m0 5, le_max_right m0 5, fun V _ _ G _ hfree _ hχ => ?_⟩
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap e
  have hχ' : (m0 : ℕ∞) ≤ G'.chromaticNumber := by
    have hle : G.chromaticNumber ≤ G'.chromaticNumber :=
      SimpleGraph.chromaticNumber_mono_of_hom
        ⟨fun v => e.symm v, by intro u v huv; simpa [G', SimpleGraph.comap_adj] using huv⟩
    have hm0le : (m0 : ℕ∞) ≤ ((max m0 5 : ℕ) : ℕ∞) := by
      exact_mod_cast le_max_left m0 5
    exact hm0le.trans (hχ.trans hle)
  have hfree' : G'.CliqueFree w := by
    intro t ht
    refine hfree (t.map e.toEmbedding) ⟨?_, ?_⟩
    · intro x hx y hy hxy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
      have hab : a ≠ b := fun hab' => hxy (by simp [hab'])
      have hadj : G'.Adj a b := ht.isClique ha hb hab
      simpa [G', SimpleGraph.comap_adj] using hadj
    · rw [Finset.card_map]
      exact ht.card_eq
  have hδ' : (4 : ℕ∞) ≤ Erdos761.dichromaticNumber G' := hm0 _ G' hfree' hχ'
  exact dichromatic_of_comap G e hδ'

/-- The strong core statement at bound w implies the fixed-clique statement at bound w. -/
theorem at_of_coreStrong (w : ℕ) (h : H2CoreStrongAt w) : H2K4At w := by
  classical
  obtain ⟨m, hm5, hm⟩ := h
  refine ⟨m, fun n G hfree hχ => ?_⟩
  let S0 : Finset (Fin n) := Finset.univ
  have hχH : (m : ℕ∞) ≤ (G.induce (S0 : Set (Fin n))).chromaticNumber := by
    have hle : G.chromaticNumber ≤ (G.induce (S0 : Set (Fin n))).chromaticNumber :=
      SimpleGraph.chromaticNumber_mono_of_hom
        ⟨fun v => ⟨v, by simp [S0]⟩, by intro u v huv; exact huv⟩
    exact hχ.trans hle
  obtain ⟨T, -, hχT, hminT⟩ :=
    exists_minDegree_ge_core (V := Fin n) (G := G) (m := m) (by omega) S0 hχH
  have hfreeT : (G.induce (T : Set (Fin n))).CliqueFree w :=
    cliqueFree_induce hfree (T : Set (Fin n))
  have hδT : (4 : ℕ∞) ≤ Erdos761.dichromaticNumber (G.induce (T : Set (Fin n))) :=
    hm ↥(T : Set (Fin n)) (G.induce (T : Set (Fin n))) hfreeT hminT hχT
  exact four_le_dichromaticNumber_of_induce G (T : Set (Fin n)) hδT

end StrongCoreEquivalence

/-! ## Paley tournament T_11 -/

private abbrev V11 := ZMod 11

/-- The quadratic-residue subgroup of ZMod 11. -/
private def Q : Finset V11 := {1, 3, 4, 5, 9}

/-- A transitive four-set; every four-element acyclic subset is an affine image of this. -/
private def A0 : Finset V11 := {0, 1, 3, 4}

/-- The Paley tournament on ZMod 11: x -> y iff y - x is in Q. -/
private def T : Digraph V11 :=
  { Adj := fun x y => x ≠ y ∧ (y - x) ∈ Q }

private instance instDecidableAdj : DecidableRel T.Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y ∧ (y - x) ∈ Q))

lemma Q_dichotomy :
    ∀ d : V11, d ≠ 0 → (d ∈ Q ∨ -d ∈ Q) ∧ ¬ (d ∈ Q ∧ -d ∈ Q) := by
  decide

lemma T_tournament {x y : V11} (hxy : x ≠ y) : T.Adj x y ↔ ¬ T.Adj y x := by
  have hd : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
  have h := Q_dichotomy (y - x) hd
  have hneg : x - y = -(y - x) := (neg_sub y x).symm
  constructor
  · rintro ⟨_, hq⟩ ⟨_, hq'⟩
    have hq'' : -(y - x) ∈ Q := hneg ▸ hq'
    exact h.2 ⟨hq, hq''⟩
  · intro hnot
    refine ⟨hxy, ?_⟩
    by_contra hq
    have hq' : -(y - x) ∈ Q := h.1.resolve_left hq
    have hq'' : x - y ∈ Q := hneg.symm ▸ hq'
    exact hnot ⟨Ne.symm hxy, hq''⟩

lemma T_isOrientation : T.IsOrientation (⊤ : SimpleGraph V11) := by
  refine ⟨fun u v h => ?_, fun u v h => T_tournament h⟩
  simpa using h.1

lemma not_isAcyclicOn_of_triangle {S : Set V11} {x y z : V11}
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (hxy : T.Adj x y) (hyz : T.Adj y z) (hzx : T.Adj z x) :
    ¬ Erdos761.IsAcyclicOn T S := by
  intro hac
  have h1 : Relation.TransGen (fun a b : V11 => a ∈ S ∧ b ∈ S ∧ T.Adj a b) x y :=
    Relation.TransGen.single ⟨hx, hy, hxy⟩
  have h2 : Relation.TransGen (fun a b : V11 => a ∈ S ∧ b ∈ S ∧ T.Adj a b) x z :=
    h1.tail ⟨hy, hz, hyz⟩
  have h3 : Relation.TransGen (fun a b : V11 => a ∈ S ∧ b ∈ S ∧ T.Adj a b) x x :=
    h2.tail ⟨hz, hx, hzx⟩
  exact hac x h3

/-- A finite set contains a directed triangle of T. -/
private abbrev HasTri (S : Finset V11) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, T.Adj x y ∧ T.Adj y z ∧ T.Adj z x

lemma not_isAcyclicOn_of_hasTri {S : Finset V11} (h : HasTri S) :
    ¬ Erdos761.IsAcyclicOn T (S : Set V11) := by
  obtain ⟨x, hx, y, hy, z, hz, hxy, hyz, hzx⟩ := h
  exact not_isAcyclicOn_of_triangle (show x ∈ (S : Set V11) from by simpa using hx)
    (show y ∈ (S : Set V11) from by simpa using hy)
    (show z ∈ (S : Set V11) from by simpa using hz) hxy hyz hzx

lemma hasTri_mono {S U : Finset V11} (hSU : S ⊆ U) (h : HasTri S) : HasTri U := by
  obtain ⟨x, hx, y, hy, z, hz, hxy, hyz, hzx⟩ := h
  exact ⟨x, hSU hx, y, hSU hy, z, hSU hz, hxy, hyz, hzx⟩

lemma Q_mul_mem_iff :
    ∀ a : V11, a ∈ Q → ∀ d : V11, a * d ∈ Q ↔ d ∈ Q := by
  decide

lemma Q_mul_inj :
    ∀ a : V11, a ∈ Q → ∀ x y : V11, a * x = a * y → x = y := by
  decide

lemma T_adj_add_iff (x y c : V11) :
    T.Adj (x + c) (y + c) ↔ T.Adj x y := by
  unfold T
  have hsub : (y + c) - (x + c) = y - x := by ring
  constructor
  · rintro ⟨hne, hq⟩
    refine ⟨fun h => hne (by rw [h]), ?_⟩
    rwa [hsub] at hq
  · rintro ⟨hne, hq⟩
    refine ⟨fun h => hne (add_right_cancel h), ?_⟩
    rwa [hsub]

lemma T_adj_mul_iff {a : V11} (ha : a ∈ Q) (x y : V11) :
    T.Adj (a * x) (a * y) ↔ T.Adj x y := by
  unfold T
  have hsub : a * y - a * x = a * (y - x) := by ring
  constructor
  · rintro ⟨hne, hq⟩
    refine ⟨fun h => hne (by rw [h]), ?_⟩
    have hq' : a * (y - x) ∈ Q := hsub ▸ hq
    exact (Q_mul_mem_iff a ha (y - x)).mp hq'
  · rintro ⟨hne, hq⟩
    refine ⟨fun h => hne (Q_mul_inj a ha x y h), ?_⟩
    rw [hsub]
    exact (Q_mul_mem_iff a ha (y - x)).mpr hq

lemma isAcyclicOn_preimage {f : V11 → V11}
    (hadj : ∀ x y, T.Adj (f x) (f y) ↔ T.Adj x y)
    {S : Set V11} (hac : Erdos761.IsAcyclicOn T S) :
    Erdos761.IsAcyclicOn T (f ⁻¹' S) := by
  intro v hv
  have hstep : ∀ a b : V11, (a ∈ f ⁻¹' S ∧ b ∈ f ⁻¹' S ∧ T.Adj a b) →
      (f a ∈ S ∧ f b ∈ S ∧ T.Adj (f a) (f b)) := by
    intro a b h
    refine ⟨?_, ?_, (hadj a b).mpr h.2.2⟩
    · simpa only [Set.mem_preimage] using h.1
    · simpa only [Set.mem_preimage] using h.2.1
  have hlift := (Relation.TransGen.lift
    (r := fun a b : V11 => a ∈ f ⁻¹' S ∧ b ∈ f ⁻¹' S ∧ T.Adj a b)
    (p := fun a b : V11 => a ∈ S ∧ b ∈ S ∧ T.Adj a b)
    f hstep) v v hv
  exact hac (f v) hlift

lemma image_sub_add (S : Finset V11) (s : V11) :
    (S.image (fun y => y - s)).image (fun z => z + s) = S := by
  ext x
  constructor
  · intro hx
    obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp hx
    obtain ⟨y, hy, hyz⟩ := Finset.mem_image.mp hz
    have hxy : x = y := by
      calc
        x = z + s := hzx.symm
        _ = (y - s) + s := by rw [hyz]
        _ = y := sub_add_cancel y s
    rw [hxy]
    exact hy
  · intro hx
    refine Finset.mem_image.mpr ⟨x - s, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
    · exact sub_add_cancel x s

lemma card_image_sub (S : Finset V11) (s : V11) :
    (S.image (fun y => y - s)).card = S.card := by
  apply Finset.card_image_of_injOn
  intro a _ b _ h
  have h' := congrArg (fun x : V11 => x + s) h
  rwa [sub_add_cancel, sub_add_cancel] at h'

lemma image_sub_acyclic (S : Finset V11) (s : V11)
    (hac : Erdos761.IsAcyclicOn T (S : Set V11)) :
    Erdos761.IsAcyclicOn T ((S.image (fun y => y - s) : Finset V11) : Set V11) := by
  have hpre : ((fun x : V11 => x + s) ⁻¹' (S : Set V11)) =
      ((S.image (fun y => y - s) : Finset V11) : Set V11) := by
    ext x
    constructor
    · intro hx
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x + s, hx, by ring⟩)
    · intro hx
      obtain ⟨y, hyS, hyx⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      show x + s ∈ S
      rw [← hyx, sub_add_cancel]
      exact hyS
  rw [← hpre]
  exact isAcyclicOn_preimage (f := fun x : V11 => x + s)
    (fun x y => T_adj_add_iff x y s) hac

lemma erase_zero_image_sub_subset_Q {S : Finset V11} {s : V11}
    (hsource : ∀ x ∈ S, x ≠ s → T.Adj s x) :
    (S.image (fun y => y - s)).erase 0 ⊆ Q := by
  intro x hx
  obtain ⟨hx0, hxS'⟩ := Finset.mem_erase.mp hx
  obtain ⟨y, hyS, hyx⟩ := Finset.mem_image.mp hxS'
  have hys : y ≠ s := by
    intro h
    rw [h, sub_self] at hyx
    exact hx0 hyx.symm
  have hadj : T.Adj s y := hsource y hyS hys
  have hq : y - s ∈ Q := hadj.2
  rwa [hyx] at hq

lemma hasTri_of_Q_card_ge_four :
    ∀ R : Finset V11, R ⊆ Q → 4 ≤ R.card → HasTri R := by
  decide

lemma quad_affine_of_not_hasTri :
    ∀ R : Finset V11, R ⊆ Q → R.card = 3 → ¬ HasTri (insert 0 R) →
      ∃ a : V11, a ∈ Q ∧ insert 0 R = A0.image (fun t => a * t) := by
  decide

lemma exists_source_of_acyclic (S : Finset V11) :
    Erdos761.IsAcyclicOn T (S : Set V11) → S.Nonempty →
    ∃ s ∈ S, ∀ x ∈ S, x ≠ s → T.Adj s x := by
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hac hne
    obtain ⟨v, hv⟩ := hne
    by_cases hR : (S.erase v).Nonempty
    · have hsub : ((S.erase v : Finset V11) : Set V11) ⊆ (S : Set V11) := by
        intro x hx
        exact Finset.mem_coe.mpr
          (Finset.mem_of_mem_erase (Finset.mem_coe.mp hx))
      have hacR : Erdos761.IsAcyclicOn T ((S.erase v : Finset V11) : Set V11) :=
        isAcyclicOn_mono hsub hac
      obtain ⟨s, hsR, hsource⟩ := ih (S.erase v) (Finset.erase_ssubset hv) hacR hR
      have hsS : s ∈ S := Finset.mem_of_mem_erase hsR
      have hsv : s ≠ v := (Finset.mem_erase.mp hsR).1
      by_cases hAdv : T.Adj s v
      · refine ⟨s, hsS, ?_⟩
        intro x hx hxs
        by_cases hxv : x = v
        · rw [hxv]
          exact hAdv
        · have hxR : x ∈ S.erase v := Finset.mem_erase.mpr ⟨hxv, hx⟩
          exact hsource x hxR hxs
      · have hvs : T.Adj v s := (T_tournament (Ne.symm hsv)).mpr hAdv
        refine ⟨v, hv, ?_⟩
        intro x hx hxv
        have hxR : x ∈ S.erase v := Finset.mem_erase.mpr ⟨hxv, hx⟩
        by_cases hxs : x = s
        · rw [hxs]
          exact hvs
        · have hsx : T.Adj s x := hsource x hxR hxs
          by_contra hvx
          have hxv' : T.Adj x v := (T_tournament hxv).mpr hvx
          have hcontra : ¬ Erdos761.IsAcyclicOn T (S : Set V11) :=
            not_isAcyclicOn_of_triangle
              (show v ∈ (S : Set V11) from by simpa using hv)
              (show s ∈ (S : Set V11) from by simpa using hsS)
              (show x ∈ (S : Set V11) from by simpa using hx)
              hvs hsx hxv'
          exact hcontra hac
    · have hempty : S.erase v = ∅ := Finset.not_nonempty_iff_eq_empty.mp hR
      refine ⟨v, hv, ?_⟩
      intro x hx hxv
      exfalso
      have hxR : x ∈ S.erase v := Finset.mem_erase.mpr ⟨hxv, hx⟩
      rw [hempty] at hxR
      exact Finset.notMem_empty x hxR

lemma acyclic_four_eq_affine {S : Finset V11} (hcard : S.card = 4)
    (hac : Erdos761.IsAcyclicOn T (S : Set V11)) :
    ∃ a : V11, a ∈ Q ∧ ∃ s : V11, S = A0.image (fun x => a * x + s) := by
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨s, hsS, hsource⟩ := exists_source_of_acyclic S hac hne
  let S' : Finset V11 := S.image (fun y => y - s)
  have hacS' : Erdos761.IsAcyclicOn T (S' : Set V11) := image_sub_acyclic S s hac
  have h0 : (0 : V11) ∈ S' := Finset.mem_image.mpr ⟨s, hsS, sub_self s⟩
  let R : Finset V11 := S'.erase 0
  have hRQ : R ⊆ Q := erase_zero_image_sub_subset_Q hsource
  have hcardS' : S'.card = 4 := by
    dsimp [S']
    rw [card_image_sub S s, hcard]
  have hRcard : R.card = 3 := by
    dsimp [R]
    rw [Finset.card_erase_of_mem h0, hcardS']
  have hinsert : insert 0 R = S' := by
    dsimp [R]
    exact Finset.insert_erase h0
  have hno : ¬ HasTri (insert 0 R) := by
    intro htri
    rw [hinsert] at htri
    exact not_isAcyclicOn_of_hasTri htri hacS'
  obtain ⟨a, haQ, hS'eq⟩ := quad_affine_of_not_hasTri R hRQ hRcard hno
  have hS'form : S' = A0.image (fun t => a * t) := by
    rw [← hinsert, hS'eq]
  refine ⟨a, haQ, s, ?_⟩
  have hSeq : S = S'.image (fun z => z + s) := (image_sub_add S s).symm
  rw [hSeq, hS'form, Finset.image_image]
  rfl

lemma acyclic_card_le_four (S : Finset V11)
    (hac : Erdos761.IsAcyclicOn T (S : Set V11)) : S.card ≤ 4 := by
  by_contra hnot
  have h5 : 5 ≤ S.card := by omega
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨s, hsS, hsource⟩ := exists_source_of_acyclic S hac hne
  let S' : Finset V11 := S.image (fun y => y - s)
  have hacS' : Erdos761.IsAcyclicOn T (S' : Set V11) := image_sub_acyclic S s hac
  have h0 : (0 : V11) ∈ S' := Finset.mem_image.mpr ⟨s, hsS, sub_self s⟩
  let R : Finset V11 := S'.erase 0
  have hRQ : R ⊆ Q := erase_zero_image_sub_subset_Q hsource
  have hcardS' : S'.card = S.card := card_image_sub S s
  have hRcard : 4 ≤ R.card := by
    dsimp [R]
    rw [Finset.card_erase_of_mem h0, hcardS']
    omega
  have hRtri : HasTri R := hasTri_of_Q_card_ge_four R hRQ hRcard
  have hsub : R ⊆ S' := Finset.erase_subset 0 S'
  have hS'tri : HasTri S' := hasTri_mono hsub hRtri
  exact not_isAcyclicOn_of_hasTri hS'tri hacS'

lemma exists_third_color :
    ∀ i j : Fin 3, i ≠ j → ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
  decide

lemma eq_third_color :
    ∀ i j k x : Fin 3, i ≠ j → k ≠ i → k ≠ j → x ≠ i → x ≠ j → x = k := by
  decide

lemma complement_hasTri_affine_images :
    ∀ a1 s1 a2 s2 : V11, a1 ∈ Q → a2 ∈ Q →
      Disjoint (A0.image (fun x => a1 * x + s1))
        (A0.image (fun x => a2 * x + s2)) →
      HasTri (Finset.univ \
        (A0.image (fun x => a1 * x + s1) ∪ A0.image (fun x => a2 * x + s2))) := by
  decide

lemma paley11_not_dicolorable_three_V11 :
    ∀ c : V11 → Fin 3, ∃ i : Fin 3,
      ¬ Erdos761.IsAcyclicOn T {v | c v = i} := by
  intro c
  by_contra h
  push Not at h
  let A : Fin 3 → Finset V11 := fun i => Finset.univ.filter (fun v => c v = i)
  have hclass : ∀ i : Fin 3, ((A i : Finset V11) : Set V11) = {v : V11 | c v = i} := by
    intro i
    ext v
    constructor
    · intro hv
      exact (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
    · intro hv
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩)
  have hacA : ∀ i : Fin 3, Erdos761.IsAcyclicOn T (A i : Set V11) := by
    intro i
    rw [hclass i]
    exact h i
  have hcard_le : ∀ i : Fin 3, (A i).card ≤ 4 := fun i => acyclic_card_le_four (A i) (hacA i)
  have hsum : ∑ i : Fin 3, (A i).card = 11 := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset V11)) (t := (Finset.univ : Finset (Fin 3))) (f := c)
      (fun v _ => Finset.mem_univ (c v))
    have hcu : (Finset.univ : Finset V11).card = 11 := by
      rw [Finset.card_univ, ZMod.card]
    rw [hcu] at hfib
    simpa [A] using hfib.symm
  have h012 : (A 0).card + (A 1).card + (A 2).card = 11 := by
    have hs := hsum
    rw [Fin.sum_univ_three] at hs
    exact hs
  have hex : ∃ i j : Fin 3, i ≠ j ∧ (A i).card = 4 ∧ (A j).card = 4 := by
    have h0 := hcard_le 0
    have h1 := hcard_le 1
    have h2 := hcard_le 2
    by_cases hA0 : (A 0).card = 4
    · have hrest : (A 1).card + (A 2).card = 7 := by omega
      by_cases hA1 : (A 1).card = 4
      · exact ⟨0, 1, by decide, hA0, hA1⟩
      · have hA2 : (A 2).card = 4 := by omega
        exact ⟨0, 2, by decide, hA0, hA2⟩
    · have hA1 : (A 1).card = 4 := by omega
      have hA2 : (A 2).card = 4 := by omega
      exact ⟨1, 2, by decide, hA1, hA2⟩
  obtain ⟨i, j, hij, hci, hcj⟩ := hex
  have hBj_acyc : Erdos761.IsAcyclicOn T (A j : Set V11) := hacA j
  obtain ⟨a2, ha2Q, s2, hBj_eq⟩ := acyclic_four_eq_affine hcj hBj_acyc
  obtain ⟨a1, ha1Q, s1, hBi_eq⟩ := acyclic_four_eq_affine hci (hacA i)
  have hdisj : Disjoint (A i) (A j) := by
    rw [Finset.disjoint_left]
    intro v hvi hvj
    dsimp [A] at hvi hvj
    have h1 : c v = i := (Finset.mem_filter.mp hvi).2
    have h2 : c v = j := (Finset.mem_filter.mp hvj).2
    exact hij (h1.symm.trans h2)
  have hdisj_aff : Disjoint (A0.image (fun x => a1 * x + s1))
      (A0.image (fun x => a2 * x + s2)) := by
    rw [← hBi_eq, ← hBj_eq]
    exact hdisj
  have hcomp_tri : HasTri (Finset.univ \ (A i ∪ A j)) := by
    have h := complement_hasTri_affine_images a1 s1 a2 s2 ha1Q ha2Q hdisj_aff
    rwa [← hBi_eq, ← hBj_eq] at h
  obtain ⟨k, hki, hkj⟩ := exists_third_color i j hij
  have hCeq : (Finset.univ \ (A i ∪ A j)) = A k := by
    ext v
    constructor
    · intro hv
      rw [Finset.mem_sdiff, Finset.mem_union] at hv
      have hvi : c v ≠ i := by
        intro h
        have hmem : v ∈ A i := by
          dsimp [A]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩
        exact hv.2 (Or.inl hmem)
      have hvj : c v ≠ j := by
        intro h
        have hmem : v ∈ A j := by
          dsimp [A]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩
        exact hv.2 (Or.inr hmem)
      have hvk : c v = k := eq_third_color i j k (c v) hij hki hkj hvi hvj
      dsimp [A]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvk⟩
    · intro hv
      dsimp [A] at hv
      have hck : c v = k := (Finset.mem_filter.mp hv).2
      rw [Finset.mem_sdiff, Finset.mem_union]
      refine ⟨Finset.mem_univ v, ?_⟩
      rintro (hvi | hvj)
      · dsimp [A] at hvi
        have hcvi : c v = i := (Finset.mem_filter.mp hvi).2
        exact hki (hck.symm.trans hcvi)
      · dsimp [A] at hvj
        have hcvj : c v = j := (Finset.mem_filter.mp hvj).2
        exact hkj (hck.symm.trans hcvj)
  have hAk_tri : HasTri (A k) := by
    rw [← hCeq]
    exact hcomp_tri
  exact not_isAcyclicOn_of_hasTri hAk_tri (hacA k)

theorem paley11_not_dicolorable_three :
    ∀ c : Fin 11 → Fin 3, ∃ i : Fin 3,
      ¬ Erdos761.IsAcyclicOn T {v | c v = i} := by
  exact paley11_not_dicolorable_three_V11

theorem paley11_not_dicolorable :
    ¬ Erdos761.Dicolorable (⊤ : SimpleGraph V11) 3 := by
  intro hdc
  obtain ⟨c, hc⟩ := hdc T T_isOrientation
  obtain ⟨i, hi⟩ := paley11_not_dicolorable_three c
  exact hi (hc i)

theorem not_cliqueFree_eleven_dichromatic_ge_four
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : ¬ G.CliqueFree 11) :
    (4 : ℕ∞) ≤ Erdos761.dichromaticNumber G := by
  classical
  apply four_le_dichromaticNumber_of_not_dicolorable_three
  intro hdc
  unfold SimpleGraph.CliqueFree at hG
  push Not at hG
  obtain ⟨t, ht⟩ := hG
  have hcard : Fintype.card (Fin 11) = Fintype.card t := by
    rw [Fintype.card_fin, Fintype.card_coe, ht.card_eq]
  let eq := Fintype.equivOfCardEq hcard
  let e : Fin 11 → V := fun x => (eq x : V)
  have he_inj : Function.Injective e := fun x y hxy =>
    eq.injective (Subtype.ext hxy)
  have he_adj : ∀ x y : Fin 11, x ≠ y → G.Adj (e x) (e y) := by
    intro x y hxy
    exact ht.isClique (eq x).2 (eq y).2 (fun h => hxy (eq.injective (Subtype.ext h)))
  have hTne : ∀ {x y : Fin 11}, T.Adj x y → x ≠ y := by
    intro x y hxy hxy_eq
    subst hxy_eq
    have htop : (⊤ : SimpleGraph (Fin 11)).Adj x x := T_isOrientation.1 x x hxy
    exact (SimpleGraph.top_adj (V := Fin 11) x x).mp htop rfl
  have hTanti : ∀ x y : Fin 11, T.Adj x y → ¬ T.Adj y x := by
    intro x y hxy
    have hne : x ≠ y := hTne hxy
    have hiff := T_isOrientation.2 x y ((SimpleGraph.top_adj (V := Fin 11) x y).mpr hne)
    exact hiff.mp hxy
  let _ : LinearOrder V := IsWellOrder.linearOrder WellOrderingRel
  let R : V → V → Prop := fun u v =>
    if u ∈ Set.range e ∧ v ∈ Set.range e then
      ∃ x y : Fin 11, e x = u ∧ e y = v ∧ T.Adj x y
    else u < v
  have hR_range : ∀ x y : Fin 11, R (e x) (e y) ↔ T.Adj x y := by
    intro x y
    have hmem : e x ∈ Set.range e ∧ e y ∈ Set.range e :=
      ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩
    dsimp only [R]
    simp only [if_pos hmem]
    constructor
    · rintro ⟨a, b, ha, hb, hab⟩
      have hax : a = x := he_inj ha
      have hby : b = y := he_inj hb
      simpa [hax, hby] using hab
    · intro hxy
      exact ⟨x, y, rfl, rfl, hxy⟩
  have hR_or : ∀ {u v : V}, G.Adj u v → (R u v ↔ ¬ R v u) := by
    intro u v huv
    by_cases hr : u ∈ Set.range e ∧ v ∈ Set.range e
    · obtain ⟨hu, hv⟩ := hr
      obtain ⟨x, rfl⟩ := hu
      obtain ⟨y, rfl⟩ := hv
      have hxy_ne : x ≠ y := fun h => (G.ne_of_adj huv) (by rw [h])
      rw [hR_range x y, hR_range y x]
      exact T_isOrientation.2 x y ((SimpleGraph.top_adj (V := Fin 11) x y).mpr hxy_ne)
    · have hr' : ¬ (v ∈ Set.range e ∧ u ∈ Set.range e) :=
        fun h => hr ⟨h.2, h.1⟩
      have hRuv : R u v ↔ u < v := by
        dsimp only [R]
        simp only [if_neg hr]
      have hRvu : R v u ↔ v < u := by
        dsimp only [R]
        simp only [if_neg hr']
      have hne : u ≠ v := G.ne_of_adj huv
      have hlt : u < v ↔ ¬ v < u := by
        constructor
        · intro h h'
          exact lt_asymm h h'
        · intro h
          rcases lt_or_gt_of_ne hne with h1 | h1
          · exact h1
          · exact absurd h1 h
      rw [hRuv, hRvu, hlt]
  let D : Digraph V := ⟨fun u v => G.Adj u v ∧ R u v⟩
  have hD : D.IsOrientation G := by
    refine ⟨fun u v huv => huv.1, fun u v huv => ?_⟩
    have hvu : G.Adj v u := huv.symm
    have hanti := hR_or huv
    constructor
    · rintro ⟨_, h1⟩ ⟨_, h2⟩
      exact hanti.mp h1 h2
    · intro hnot
      refine ⟨huv, ?_⟩
      by_contra h1
      have h2 : ¬ R v u := fun h2 => hnot ⟨hvu, h2⟩
      exact h1 (hanti.mpr h2)
  obtain ⟨c, hc⟩ := hdc D hD
  let c' : Fin 11 → Fin 3 := fun x => c (e x)
  have hTacyc : ∀ i : Fin 3, Erdos761.IsAcyclicOn T {v : Fin 11 | c' v = i} := by
    intro i x hx
    refine hc i (e x) ?_
    have hstep : ∀ a b : Fin 11,
        (a ∈ {v : Fin 11 | c' v = i} ∧ b ∈ {v : Fin 11 | c' v = i} ∧ T.Adj a b) →
        (e a ∈ {v : V | c v = i} ∧ e b ∈ {v : V | c v = i} ∧ D.Adj (e a) (e b)) := by
      intro a b hab
      obtain ⟨ha, hb, hTab⟩ := hab
      have hne : a ≠ b := hTne hTab
      exact ⟨ha, hb, he_adj a b hne, (hR_range a b).mpr hTab⟩
    have hlift := (Relation.TransGen.lift
      (r := fun a b : Fin 11 =>
        a ∈ {v : Fin 11 | c' v = i} ∧ b ∈ {v : Fin 11 | c' v = i} ∧ T.Adj a b)
      (p := fun u v : V =>
        u ∈ {v : V | c v = i} ∧ v ∈ {v : V | c v = i} ∧ D.Adj u v)
      e hstep) x x hx
    exact hlift
  obtain ⟨i, hi⟩ := paley11_not_dicolorable_three c'
  exact hi (hTacyc i)

/-! ## Generic tournament-to-clique sharpening -/

section TournamentSharpening

/-- If a tournament T on w vertices has no partition into three acyclic sets, then every
graph that is not K_w-free has dichromatic number at least 4. -/
theorem tournament_not_dicolorable_three_imp_not_cliqueFree_dichromatic_ge_four
    {w : ℕ} (T : Digraph (Fin w))
    (hTori : T.IsOrientation (⊤ : SimpleGraph (Fin w)))
    (hT : ∀ c : Fin w → Fin 3, ∃ i : Fin 3, ¬ Erdos761.IsAcyclicOn T {v | c v = i})
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (hG : ¬ G.CliqueFree w) :
    (4 : ℕ∞) ≤ Erdos761.dichromaticNumber G := by
  classical
  unfold SimpleGraph.CliqueFree at hG
  push Not at hG
  obtain ⟨t, ht⟩ := hG
  have hcard : Fintype.card (Fin w) = Fintype.card t := by
    rw [Fintype.card_fin, Fintype.card_coe, ht.card_eq]
  let eq := Fintype.equivOfCardEq hcard
  let e : Fin w → V := fun x => (eq x : V)
  have he_inj : Function.Injective e := fun x y hxy =>
    eq.injective (Subtype.ext hxy)
  have he_adj : ∀ x y : Fin w, x ≠ y → G.Adj (e x) (e y) := by
    intro x y hxy
    exact ht.isClique (eq x).2 (eq y).2 (fun h => hxy (eq.injective (Subtype.ext h)))
  have hTne : ∀ {x y : Fin w}, T.Adj x y → x ≠ y := by
    intro x y hxy hxy_eq
    subst hxy_eq
    have htop : (⊤ : SimpleGraph (Fin w)).Adj x x := hTori.1 x x hxy
    exact (SimpleGraph.top_adj (V := Fin w) x x).mp htop rfl
  have hTanti : ∀ x y : Fin w, T.Adj x y → ¬ T.Adj y x := by
    intro x y hxy
    have hne : x ≠ y := hTne hxy
    have hiff := hTori.2 x y ((SimpleGraph.top_adj (V := Fin w) x y).mpr hne)
    exact hiff.mp hxy
  let _ : LinearOrder V := IsWellOrder.linearOrder WellOrderingRel
  let R : V → V → Prop := fun u v =>
    if u ∈ Set.range e ∧ v ∈ Set.range e then
      ∃ x y : Fin w, e x = u ∧ e y = v ∧ T.Adj x y
    else u < v
  have hR_range : ∀ x y : Fin w, R (e x) (e y) ↔ T.Adj x y := by
    intro x y
    have hmem : e x ∈ Set.range e ∧ e y ∈ Set.range e :=
      ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩
    dsimp only [R]
    simp only [if_pos hmem]
    constructor
    · rintro ⟨a, b, ha, hb, hab⟩
      have hax : a = x := he_inj ha
      have hby : b = y := he_inj hb
      simpa [hax, hby] using hab
    · intro hxy
      exact ⟨x, y, rfl, rfl, hxy⟩
  have hR_or : ∀ {u v : V}, G.Adj u v → (R u v ↔ ¬ R v u) := by
    intro u v huv
    by_cases hr : u ∈ Set.range e ∧ v ∈ Set.range e
    · obtain ⟨hu, hv⟩ := hr
      obtain ⟨x, rfl⟩ := hu
      obtain ⟨y, rfl⟩ := hv
      have hxy_ne : x ≠ y := fun h => (G.ne_of_adj huv) (by rw [h])
      rw [hR_range x y, hR_range y x]
      exact hTori.2 x y ((SimpleGraph.top_adj (V := Fin w) x y).mpr hxy_ne)
    · have hr' : ¬ (v ∈ Set.range e ∧ u ∈ Set.range e) :=
        fun h => hr ⟨h.2, h.1⟩
      have hRuv : R u v ↔ u < v := by
        dsimp only [R]
        simp only [if_neg hr]
      have hRvu : R v u ↔ v < u := by
        dsimp only [R]
        simp only [if_neg hr']
      have hne : u ≠ v := G.ne_of_adj huv
      have hlt : u < v ↔ ¬ v < u := by
        constructor
        · intro h h'
          exact lt_asymm h h'
        · intro h
          rcases lt_or_gt_of_ne hne with h1 | h1
          · exact h1
          · exact absurd h1 h
      rw [hRuv, hRvu, hlt]
  let D : Digraph V := ⟨fun u v => G.Adj u v ∧ R u v⟩
  have hD : D.IsOrientation G := by
    refine ⟨fun u v huv => huv.1, fun u v huv => ?_⟩
    have hvu : G.Adj v u := huv.symm
    have hanti := hR_or huv
    constructor
    · rintro ⟨_, h1⟩ ⟨_, h2⟩
      exact hanti.mp h1 h2
    · intro hnot
      refine ⟨huv, ?_⟩
      by_contra h1
      have h2 : ¬ R v u := fun h2 => hnot ⟨hvu, h2⟩
      exact h1 (hanti.mpr h2)
  apply four_le_dichromaticNumber_of_not_dicolorable_three
  intro hdc
  obtain ⟨c, hc⟩ := hdc D hD
  let c' : Fin w → Fin 3 := fun x => c (e x)
  have hTacyc : ∀ i : Fin 3, Erdos761.IsAcyclicOn T {v : Fin w | c' v = i} := by
    intro i x hx
    refine hc i (e x) ?_
    have hstep : ∀ {a b : Fin w},
        (a ∈ {v : Fin w | c' v = i} ∧ b ∈ {v : Fin w | c' v = i} ∧ T.Adj a b) →
        (e a ∈ {v : V | c v = i} ∧ e b ∈ {v : V | c v = i} ∧ D.Adj (e a) (e b)) := by
      intro a b hab
      obtain ⟨ha, hb, hTab⟩ := hab
      have hne : a ≠ b := hTne hTab
      exact ⟨ha, hb, he_adj a b hne, (hR_range a b).mpr hTab⟩
    have hlift : ∀ {a b : Fin w},
        Relation.TransGen (fun a b : Fin w =>
          a ∈ {v : Fin w | c' v = i} ∧ b ∈ {v : Fin w | c' v = i} ∧ T.Adj a b) a b →
        Relation.TransGen (fun u v : V =>
          u ∈ {v : V | c v = i} ∧ v ∈ {v : V | c v = i} ∧ D.Adj u v) (e a) (e b) := by
      intro a b hab
      induction hab with
      | single h' => exact Relation.TransGen.single (hstep h')
      | tail _ h' ih => exact ih.tail (hstep h')
    exact hlift hx
  obtain ⟨i, hi⟩ := hT c'
  exact hi (hTacyc i)

/-- Under a non-3-dicolourable tournament on `Fin w`, the k = 4 leaf is equivalent to the
fixed-clique instance at w. -/
theorem h2_k_four_iff_at_of_tournament
    {w : ℕ} (T : Digraph (Fin w))
    (hTori : T.IsOrientation (⊤ : SimpleGraph (Fin w)))
    (hT : ∀ c : Fin w → Fin 3, ∃ i : Fin 3, ¬ Erdos761.IsAcyclicOn T {v | c v = i}) :
    h2_k_four_stmt ↔ H2K4At w := by
  classical
  constructor
  · intro h
    exact h w
  · intro h
    obtain ⟨m, hm⟩ := h
    intro w'
    refine ⟨m, fun n G hfree hχ => ?_⟩
    by_cases hw : G.CliqueFree w
    · exact hm n G hw hχ
    · exact tournament_not_dicolorable_three_imp_not_cliqueFree_dichromatic_ge_four
        T hTori hT G hw

/-- Combining the tournament sharpening with the core equivalence: under a
non-3-dicolourable tournament on `Fin w`, the k = 4 leaf is equivalent to the
minimum-degree-4 core form at w. -/
theorem h2_k_four_iff_core_at_of_tournament
    {w : ℕ} (T : Digraph (Fin w))
    (hTori : T.IsOrientation (⊤ : SimpleGraph (Fin w)))
    (hT : ∀ c : Fin w → Fin 3, ∃ i : Fin 3, ¬ Erdos761.IsAcyclicOn T {v | c v = i}) :
    h2_k_four_stmt ↔ H2Core4At w :=
  (h2_k_four_iff_at_of_tournament T hTori hT).trans (h2_at_iff_core_at w)

/-- Conditional instance at w = 11: given a non-3-dicolourable tournament on `Fin 11`,
the k = 4 leaf is equivalent to the minimum-degree-4 core form at K_11. -/
theorem h2_k_four_iff_core_at_eleven_of_paley
    (T : Digraph (Fin 11))
    (hTori : T.IsOrientation (⊤ : SimpleGraph (Fin 11)))
    (hT : ∀ c : Fin 11 → Fin 3, ∃ i : Fin 3, ¬ Erdos761.IsAcyclicOn T {v | c v = i}) :
    h2_k_four_stmt ↔ H2Core4At 11 :=
  h2_k_four_iff_core_at_of_tournament T hTori hT

/-- Sanity instance: the core equivalence specialized to w = 27. -/
theorem h2_at_iff_core_at_twentyseven : H2K4At 27 ↔ H2Core4At 27 :=
  h2_at_iff_core_at 27

end TournamentSharpening

/-- Unconditional equivalence at w = 11 via the Paley tournament. -/
theorem h2_k_four_iff_at_eleven : h2_k_four_stmt ↔ H2K4At 11 :=
  h2_k_four_iff_at_of_tournament (w := 11) T T_isOrientation paley11_not_dicolorable_three

/-- Unconditional equivalence with the minimum-degree-4 core form at w = 11. -/
theorem h2_k_four_iff_core_at_eleven : h2_k_four_stmt ↔ H2Core4At 11 :=
  h2_k_four_iff_at_eleven.trans (h2_at_iff_core_at 11)

/-- Alternate name for the unconditional equivalence with the minimum-degree-4 core
form at w = 11. -/
theorem h2_k_four_iff_core4_eleven : h2_k_four_stmt ↔ H2Core4At 11 :=
  h2_k_four_iff_core_at_eleven

/-- Under a non-3-dicolourable tournament on `Fin w`, the k = 4 leaf is equivalent
to the strong chromatic core form at clique bound w. -/
theorem h2_k_four_iff_coreStrong_of_tournament
    {w : ℕ} (T : Digraph (Fin w))
    (hTori : T.IsOrientation (⊤ : SimpleGraph (Fin w)))
    (hT : ∀ c : Fin w → Fin 3, ∃ i : Fin 3, ¬ Erdos761.IsAcyclicOn T {v | c v = i}) :
    h2_k_four_stmt ↔ H2CoreStrongAt w :=
  (h2_k_four_iff_at_of_tournament T hTori hT).trans
    ⟨coreStrong_of_at w, at_of_coreStrong w⟩

/-- Unconditional equivalence with the strong core form at w = 11. -/
theorem h2_k_four_iff_coreStrong_eleven : h2_k_four_stmt ↔ H2CoreStrongAt 11 :=
  h2_k_four_iff_coreStrong_of_tournament (w := 11) T T_isOrientation
    paley11_not_dicolorable_three




/-! ## A lexicographic power of the Paley tournament -/

section PaleyPower

private def powerTourAdj : (r : ℕ) → (Fin r → V11) → (Fin r → V11) → Prop
  | 0, _, _ => False
  | r + 1, x, y =>
      if (x 0) = (y 0) then powerTourAdj r (Fin.tail x) (Fin.tail y)
      else T.Adj (x 0) (y 0)

/-- The `r`-fold lexicographic power of the Paley tournament `T`, comparing the first
coordinate at which two words into `V11` differ. -/
private def powerTour (r : ℕ) : Digraph (Fin r → V11) :=
  { Adj := powerTourAdj r }

private lemma powerTour_isOrientation : ∀ r : ℕ,
    (powerTour r).IsOrientation (⊤ : SimpleGraph (Fin r → V11))
  | 0 => by
      refine ⟨fun x y h => False.elim h, fun x y hxy => ?_⟩
      exact False.elim (hxy (Subsingleton.elim x y))
  | r + 1 => by
      refine ⟨fun x y hxy => ?_, fun x y hxy => ?_⟩
      · by_cases h0 : x 0 = y 0
        · have htail_adj : (powerTour r).Adj (Fin.tail x) (Fin.tail y) := by
            change (if x 0 = y 0 then (powerTour r).Adj (Fin.tail x) (Fin.tail y)
              else T.Adj (x 0) (y 0)) at hxy
            rwa [if_pos h0] at hxy
          have htail_ne : Fin.tail x ≠ Fin.tail y :=
            (powerTour_isOrientation r).1 _ _ htail_adj
          intro hxy_eq
          apply htail_ne
          funext i
          have hi := congrFun hxy_eq i.succ
          simpa [Fin.tail] using hi
        · intro hxy_eq
          exact h0 (by simpa using congrFun hxy_eq 0)
      · have hne : x ≠ y := hxy
        by_cases h0 : x 0 = y 0
        · have htail_ne : Fin.tail x ≠ Fin.tail y := by
            intro ht
            apply hne
            calc x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
              _ = Fin.cons (y 0) (Fin.tail y) := by rw [h0, ht]
              _ = y := Fin.cons_self_tail y
          have hiff := (powerTour_isOrientation r).2 _ _ htail_ne
          change (if x 0 = y 0 then (powerTour r).Adj (Fin.tail x) (Fin.tail y)
              else T.Adj (x 0) (y 0)) ↔
            ¬ (if y 0 = x 0 then (powerTour r).Adj (Fin.tail y) (Fin.tail x)
              else T.Adj (y 0) (x 0))
          rw [if_pos h0, if_pos h0.symm]
          exact hiff
        · have hsym : y 0 ≠ x 0 := by
            intro hyx
            exact h0 hyx.symm
          change (if x 0 = y 0 then (powerTour r).Adj (Fin.tail x) (Fin.tail y)
              else T.Adj (x 0) (y 0)) ↔
            ¬ (if y 0 = x 0 then (powerTour r).Adj (Fin.tail y) (Fin.tail x)
              else T.Adj (y 0) (x 0))
          rw [if_neg h0, if_neg hsym]
          exact T_tournament h0

private lemma powerTour_cons_adj {r : ℕ} (a : V11) (u v : Fin r → V11) :
    (powerTour (r + 1)).Adj (Fin.cons a u) (Fin.cons a v) ↔
      (powerTour r).Adj u v := by
  simp [powerTour, powerTourAdj]

private lemma cons_mem_of_tail_mem {r : ℕ} (a : V11) (S : Finset (Fin (r + 1) → V11))
    (u : Fin r → V11) (hu : u ∈ (S.filter (fun x => x 0 = a)).image Fin.tail) :
    Fin.cons a u ∈ S := by
  classical
  obtain ⟨x, hx, htail⟩ := Finset.mem_image.mp hu
  have hxS : x ∈ S := (Finset.mem_filter.mp hx).1
  have hx0 : x 0 = a := (Finset.mem_filter.mp hx).2
  have hxEq : x = Fin.cons a u := by
    calc x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
      _ = Fin.cons a u := by rw [hx0, htail]
  simpa [hxEq] using hxS

/-- A nonempty triangle-free subset of the Paley tournament has a source. -/
private lemma exists_source_of_no_tri (P : Finset V11) (hne : P.Nonempty)
    (hno : ¬ HasTri P) :
    ∃ s ∈ P, ∀ y ∈ P, y ≠ s → T.Adj s y := by
  classical
  obtain ⟨s, hsP, hmax⟩ :=
    Finset.exists_max_image P (fun s => (P.filter (fun y => T.Adj s y)).card) hne
  refine ⟨s, hsP, fun y hy hy_ne => ?_⟩
  by_contra hnot
  have hys : T.Adj y s := (T_tournament hy_ne).mpr hnot
  let A : Finset V11 := P.filter (fun z => T.Adj s z)
  let B : Finset V11 := P.filter (fun z => T.Adj y z)
  have hAB : A ⊆ B := by
    intro z hz
    rcases Finset.mem_filter.mp hz with ⟨hzP, hsz⟩
    have hzy_ne : z ≠ y := by
      intro hzy
      exact hnot (hzy ▸ hsz)
    have hyz : T.Adj y z := by
      by_contra hno_yz
      have hzy : T.Adj z y := (T_tournament hzy_ne).mpr hno_yz
      exact hno ⟨y, hy, s, hsP, z, hzP, hys, hsz, hzy⟩
    exact Finset.mem_filter.mpr ⟨hzP, hyz⟩
  have hsB : s ∈ B := Finset.mem_filter.mpr ⟨hsP, hys⟩
  have hsA : s ∉ A := by
    intro hsA
    exact ((Finset.mem_filter.mp hsA).2).1 rfl
  have hproper : A ⊂ B := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hAB, ?_⟩
    intro hEq
    exact hsA (hEq ▸ hsB)
  have hlt := Finset.card_lt_card hproper
  have hle : B.card ≤ A.card := hmax y hy
  exact (not_lt_of_ge hle) hlt

/-- A finite triangle-free subset of the Paley tournament is acyclic. -/
private lemma acyclic_of_no_tri (P : Finset V11) (hno : ¬ HasTri P) :
    Erdos761.IsAcyclicOn T (P : Set V11) := by
  classical
  revert P
  intro P
  induction P using Finset.strongInduction with
  | H P ih =>
    intro hno
    by_cases hne : P.Nonempty
    · obtain ⟨s, hsP, hsrc⟩ := exists_source_of_no_tri P hne hno
      have hno' : ¬ HasTri (P.erase s) := by
        intro ht
        exact hno (hasTri_mono (Finset.erase_subset s P) ht)
      have hac' : Erdos761.IsAcyclicOn T ((P.erase s : Finset V11) : Set V11) :=
        ih (P.erase s) (Finset.erase_ssubset hsP) hno'
      have hno_in : ∀ z ∈ P, z ≠ s → ¬ T.Adj z s := by
        intro z hz hzs
        exact (T_tournament (Ne.symm hzs)).mp (hsrc z hz hzs)
      let R : V11 → V11 → Prop := fun a b =>
        a ∈ (P : Set V11) ∧ b ∈ (P : Set V11) ∧ T.Adj a b
      let R' : V11 → V11 → Prop := fun a b =>
        a ∈ ((P.erase s : Finset V11) : Set V11) ∧
        b ∈ ((P.erase s : Finset V11) : Set V11) ∧ T.Adj a b
      have hstep_no : ∀ a b : V11, R a b → b = s → False := by
        intro a b hab hbs
        rw [hbs] at hab
        rcases hab with ⟨haP, _, hadj⟩
        by_cases has : a = s
        · rw [has] at hadj
          exact hadj.1 rfl
        · exact hno_in a haP has hadj
      have hno_to_s : ∀ a : V11, ¬ Relation.TransGen R a s := by
        intro a ha
        induction ha using Relation.TransGen.rec with
        | single hstep =>
            exact hstep_no _ _ hstep rfl
        | tail hab hbc ih =>
            exact hstep_no _ _ hbc rfl
      have hpath_erase : ∀ a b : V11, Relation.TransGen R a b →
          a ≠ s → b ≠ s → Relation.TransGen R' a b := by
        intro a b hab
        induction hab with
        | single h =>
            intro has hbs
            rcases h with ⟨haP, hbP, hadj⟩
            refine Relation.TransGen.single ⟨?_, ?_, hadj⟩
            · exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨has, haP⟩)
            · exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hbs, hbP⟩)
        | @tail b c hab_prev hbc ih =>
            intro has hcs
            have hbs : b ≠ s := by
              intro hbs_eq
              rw [hbs_eq] at hab_prev
              exact hno_to_s a hab_prev
            have hprev' := ih has hbs
            rcases hbc with ⟨hbP, hcP, hadj⟩
            exact hprev'.tail
              ⟨Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hbs, hbP⟩),
               Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hcs, hcP⟩), hadj⟩
      intro v hv
      have hvR : Relation.TransGen R v v := by simpa [R] using hv
      by_cases hvs : v = s
      · subst hvs
        exact hno_to_s v hvR
      · exact hac' v (hpath_erase v v hvR hvs hvs)
    · intro v hv
      let R : V11 → V11 → Prop := fun a b =>
        a ∈ (P : Set V11) ∧ b ∈ (P : Set V11) ∧ T.Adj a b
      have hmem : ∀ a b : V11, Relation.TransGen R a b → a ∈ (P : Set V11) := by
        intro a b hab
        induction hab with
        | single h => exact h.1
        | tail _ _ ih => exact ih
      exact hne ⟨v, hmem v v hv⟩

/-- Every acyclic subset of the `r`-fold Paley power has at most `4^r` words. -/
private lemma powerTour_acyclic_card_le : ∀ (r : ℕ) (S : Finset (Fin r → V11)),
    Erdos761.IsAcyclicOn (powerTour r) (S : Set (Fin r → V11)) → S.card ≤ 4 ^ r
  | 0, S, hac => by
      calc S.card ≤ Fintype.card (Fin 0 → V11) := Finset.card_le_univ S
        _ = 4 ^ 0 := by simp
  | r + 1, S, hac => by
      classical
      let P : Finset V11 := S.image (fun x => x 0)
      have hPn : ¬ HasTri P := by
        rintro ⟨a, haP, b, hbP, c, hcP, hab, hbc, hca⟩
        obtain ⟨x, hxS, hx0⟩ := Finset.mem_image.mp haP
        obtain ⟨y, hyS, hy0⟩ := Finset.mem_image.mp hbP
        obtain ⟨z, hzS, hz0⟩ := Finset.mem_image.mp hcP
        have hxy_head : x 0 ≠ y 0 := by
          rw [hx0, hy0]
          exact hab.1
        have hyz_head : y 0 ≠ z 0 := by
          rw [hy0, hz0]
          exact hbc.1
        have hzx_head : z 0 ≠ x 0 := by
          rw [hz0, hx0]
          exact hca.1
        have hxy_adj : (powerTour (r + 1)).Adj x y := by
          change (if x 0 = y 0 then (powerTour r).Adj (Fin.tail x) (Fin.tail y)
            else T.Adj (x 0) (y 0))
          rw [if_neg hxy_head]
          simpa [hx0, hy0] using hab
        have hyz_adj : (powerTour (r + 1)).Adj y z := by
          change (if y 0 = z 0 then (powerTour r).Adj (Fin.tail y) (Fin.tail z)
            else T.Adj (y 0) (z 0))
          rw [if_neg hyz_head]
          simpa [hy0, hz0] using hbc
        have hzx_adj : (powerTour (r + 1)).Adj z x := by
          change (if z 0 = x 0 then (powerTour r).Adj (Fin.tail z) (Fin.tail x)
            else T.Adj (z 0) (x 0))
          rw [if_neg hzx_head]
          simpa [hz0, hx0] using hca
        let R : (Fin (r + 1) → V11) → (Fin (r + 1) → V11) → Prop := fun a b =>
          a ∈ (S : Set _) ∧ b ∈ (S : Set _) ∧ (powerTour (r + 1)).Adj a b
        have hxS' : x ∈ (S : Set _) := Finset.mem_coe.mpr hxS
        have hyS' : y ∈ (S : Set _) := Finset.mem_coe.mpr hyS
        have hzS' : z ∈ (S : Set _) := Finset.mem_coe.mpr hzS
        have hcyc : Relation.TransGen R x x :=
          ((Relation.TransGen.single ⟨hxS', hyS', hxy_adj⟩).tail
            ⟨hyS', hzS', hyz_adj⟩).tail ⟨hzS', hxS', hzx_adj⟩
        exact hac x (by simpa [R] using hcyc)
      have hPacyc : Erdos761.IsAcyclicOn T (P : Set V11) := acyclic_of_no_tri P hPn
      have hPcard : P.card ≤ 4 := acyclic_card_le_four P hPacyc
      have hfiber : ∀ a ∈ P, (S.filter (fun x => x 0 = a)).card ≤ 4 ^ r := by
        intro a haP
        let F : Finset (Fin (r + 1) → V11) := S.filter (fun x => x 0 = a)
        let Tset : Finset (Fin r → V11) := F.image Fin.tail
        have hinj : Set.InjOn (Fin.tail : (Fin (r + 1) → V11) → (Fin r → V11)) (F : Set (Fin (r + 1) → V11)) := by
          intro x hx y hy hxy
          have hx0 : x 0 = a := (Finset.mem_filter.mp hx).2
          have hy0 : y 0 = a := (Finset.mem_filter.mp hy).2
          calc x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
            _ = Fin.cons (y 0) (Fin.tail y) := by rw [hx0, hy0, hxy]
            _ = y := Fin.cons_self_tail y
        have hFcard : F.card = Tset.card := (Finset.card_image_of_injOn hinj).symm
        rw [show S.filter (fun x => x 0 = a) = F from rfl, hFcard]
        apply powerTour_acyclic_card_le r Tset
        intro u hu
        let g : (Fin r → V11) → (Fin (r + 1) → V11) := fun w => Fin.cons a w
        have hgmem : ∀ w ∈ Tset, g w ∈ S := by
          intro w hw
          exact cons_mem_of_tail_mem a S w hw
        have hstep : ∀ u v : Fin r → V11,
            (u ∈ (Tset : Set _) ∧ v ∈ (Tset : Set _) ∧ (powerTour r).Adj u v) →
            (g u ∈ (S : Set _) ∧ g v ∈ (S : Set _) ∧
              (powerTour (r + 1)).Adj (g u) (g v)) := by
          intro u v huv
          rcases huv with ⟨huT, hvT, hadj⟩
          refine ⟨Finset.mem_coe.mpr (hgmem u huT), Finset.mem_coe.mpr (hgmem v hvT), ?_⟩
          exact (powerTour_cons_adj a u v).mpr hadj
        have hcyc : Relation.TransGen
            (fun x y : Fin (r + 1) → V11 =>
              x ∈ (S : Set _) ∧ y ∈ (S : Set _) ∧ (powerTour (r + 1)).Adj x y)
            (g u) (g u) :=
          (Relation.TransGen.lift
            (r := fun x y : Fin r → V11 =>
              x ∈ (Tset : Set _) ∧ y ∈ (Tset : Set _) ∧ (powerTour r).Adj x y)
            (p := fun x y : Fin (r + 1) → V11 =>
              x ∈ (S : Set _) ∧ y ∈ (S : Set _) ∧ (powerTour (r + 1)).Adj x y)
            g hstep) u u hu
        exact hac (g u) hcyc
      have hsum : S.card = ∑ a ∈ P, (S.filter (fun x => x 0 = a)).card := by
        have hmap : Set.MapsTo (fun x : Fin (r + 1) → V11 => x 0) (↑S) (↑P) := by
          intro x hx
          exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x, Finset.mem_coe.mp hx, rfl⟩)
        have h := Finset.card_eq_sum_card_fiberwise (s := S) (t := P)
          (f := fun x : Fin (r + 1) → V11 => x 0) hmap
        simpa using h
      calc S.card = ∑ a ∈ P, (S.filter (fun x => x 0 = a)).card := hsum
        _ ≤ ∑ a ∈ P, 4 ^ r := Finset.sum_le_sum (fun a ha => hfiber a ha)
        _ = P.card * 4 ^ r := by simp [Finset.sum_const]
        _ ≤ 4 * 4 ^ r := Nat.mul_le_mul_right (4 ^ r) hPcard
        _ = 4 ^ (r + 1) := by rw [pow_succ, Nat.mul_comm]

private lemma pow_bound_11 (k : ℕ) : k * 4 ^ k < 11 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      have h4le11 : 4 ^ k ≤ 11 ^ k := Nat.pow_le_pow_left (by norm_num) k
      have hsmall : 4 ^ (k + 1) < 7 * 11 ^ k := by
        rw [pow_succ']
        have h11pos : 0 < 11 ^ k := by positivity
        nlinarith
      have hstep : (k + 1) * 4 ^ (k + 1) =
          4 * (k * 4 ^ k) + 4 ^ (k + 1) := by
        rw [pow_succ']
        ring
      calc (k + 1) * 4 ^ (k + 1)
          = 4 * (k * 4 ^ k) + 4 ^ (k + 1) := hstep
        _ < 4 * 11 ^ k + 7 * 11 ^ k := by
            have h1 : 4 * (k * 4 ^ k) < 4 * 11 ^ k :=
              Nat.mul_lt_mul_of_pos_left ih (by norm_num)
            exact Nat.add_lt_add h1 hsmall
        _ = 11 * 11 ^ k := by ring
        _ = 11 ^ (k + 1) := by rw [pow_succ]; exact Nat.mul_comm _ _

private lemma powerTour_not_dicolorable (r j : ℕ) (hj : j * 4 ^ r < 11 ^ r) :
    ¬ Erdos761.Dicolorable (⊤ : SimpleGraph (Fin r → V11)) j := by
  intro hdc
  have hO : (powerTour r).IsOrientation (⊤ : SimpleGraph (Fin r → V11)) :=
    powerTour_isOrientation r
  obtain ⟨c, hc⟩ := hdc (powerTour r) hO
  have hcardV : Fintype.card V11 = 11 := ZMod.card 11
  have htotal : Fintype.card (Fin r → V11) = 11 ^ r := by
    rw [Fintype.card_fun, Fintype.card_fin, hcardV]
  have hsum : Fintype.card (Fin r → V11) =
      ∑ i : Fin j, (Finset.univ.filter (fun x => c x = i)).card := by
    have h := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Fin r → V11)))
      (t := (Finset.univ : Finset (Fin j)))
      (f := c) (fun x _ => Finset.mem_univ _)
    simpa using h
  have hclass : ∀ i : Fin j, (Finset.univ.filter (fun x => c x = i)).card ≤ 4 ^ r := by
    intro i
    apply powerTour_acyclic_card_le r
    simpa using hc i
  have hle : Fintype.card (Fin r → V11) ≤ j * 4 ^ r := by
    calc Fintype.card (Fin r → V11)
        = ∑ i : Fin j, (Finset.univ.filter (fun x => c x = i)).card := hsum
      _ ≤ ∑ i : Fin j, 4 ^ r := Finset.sum_le_sum (fun i _ => hclass i)
      _ = j * 4 ^ r := by simp [Finset.sum_const]
  rw [htotal] at hle
  exact (not_le.mpr hj) hle

private lemma cliqueEmbedding_of_not_cliqueFree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : ℕ) (h : ¬ G.CliqueFree (11 ^ r)) :
    ∃ e : (Fin r → V11) → V, Function.Injective e ∧
      ∀ x y, x ≠ y → G.Adj (e x) (e y) := by
  classical
  unfold SimpleGraph.CliqueFree at h
  push Not at h
  obtain ⟨t, ht⟩ := h
  have hcardV : Fintype.card V11 = 11 := ZMod.card 11
  have hcard : Fintype.card (Fin r → V11) = Fintype.card t := by
    rw [Fintype.card_fun, Fintype.card_fin, hcardV, Fintype.card_coe, ht.card_eq]
  let eq := Fintype.equivOfCardEq hcard
  refine ⟨fun x => (eq x : V), fun x y hxy => eq.injective (Subtype.ext hxy),
    fun x y hxy => ?_⟩
  exact ht.isClique (eq x).2 (eq y).2 (fun h => hxy (eq.injective (Subtype.ext h)))

private lemma clique_power_not_dicolorable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r j : ℕ) (hj : j * 4 ^ r < 11 ^ r)
    (e : (Fin r → V11) → V) (he : Function.Injective e)
    (hadj : ∀ x y, x ≠ y → G.Adj (e x) (e y)) :
    ¬ Erdos761.Dicolorable G j := by
  intro hdc
  let e' : (Fin r → V11) ≃ Set.range e := Equiv.ofInjective e he
  have hsub : Erdos761.Dicolorable (G.induce (Set.range e)) j :=
    dicolorable_induce G (Set.range e) hdc
  have htrans : Erdos761.Dicolorable ((G.induce (Set.range e)).comap e') j :=
    dicolorable_comap (G.induce (Set.range e)) e' hsub
  have hgraph : (G.induce (Set.range e)).comap e' = (⊤ : SimpleGraph (Fin r → V11)) := by
    ext x y
    constructor
    · intro hxy
      rw [SimpleGraph.top_adj]
      intro hEq
      have hadjG : G.Adj (e x) (e x) := by
        rw [SimpleGraph.comap_adj, SimpleGraph.induce_adj] at hxy
        simpa [e', hEq] using hxy
      exact G.loopless.irrefl (e x) hadjG
    · intro hxy
      rw [SimpleGraph.comap_adj, SimpleGraph.induce_adj]
      have hne : x ≠ y := (SimpleGraph.top_adj x y).mp hxy
      simpa [e'] using hadj x y hne
  rw [hgraph] at htrans
  exact (powerTour_not_dicolorable r j hj) htrans

end PaleyPower


/-! ## Reduction hypotheses -/

/-- For every w there is m such that every finite K_w-free graph with chromatic number at
least m has dichromatic number at least 3. -/
def H1 : Prop :=
  ∀ w : ℕ, ∃ m : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree w →
    (m : ℕ∞) ≤ G.chromaticNumber → (3 : ℕ∞) ≤ Erdos761.dichromaticNumber G

/-- Strong chromatic core form of the k = 4 bounded-clique leaf at clique bound 11:
there is m >= 5 such that every finite K_11-free graph with minimum degree at least m - 1
and chromatic number at least m has dichromatic number at least 4. -/
def H2 : Prop := H2CoreStrongAt 11

/-- For every k >= 5 and every w there is m such that every finite K_w-free graph with
chromatic number at least m has dichromatic number at least k. -/
def H3 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∀ w : ℕ, ∃ m : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree w →
    (m : ℕ∞) ≤ G.chromaticNumber → (k : ℕ∞) ≤ Erdos761.dichromaticNumber G

theorem main : H1 → H2 → H3 → type_of% @Erdos761.erdos_761.parts.i := by
  intro h1 h2 h3 k
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · exact ⟨0, fun V _ G _ => zero_le⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.CliqueFree (11 ^ k) → (m : ℕ∞) ≤ G.chromaticNumber →
      (k : ℕ∞) ≤ Erdos761.dichromaticNumber G := by
    by_cases hk3 : k ≤ 3
    · obtain ⟨m, hm⟩ := h1 (11 ^ k)
      refine ⟨m, fun n G hG hχ => ?_⟩
      exact (by exact_mod_cast hk3 : (k : ℕ∞) ≤ 3).trans (hm n G hG hχ)
    · have hk4 : 4 ≤ k := by omega
      by_cases hk4eq : k = 4
      · subst k
        obtain ⟨m, hm⟩ := (h2_k_four_iff_coreStrong_eleven.mpr h2) (11 ^ 4)
        exact ⟨m, hm⟩
      · have hk5 : 5 ≤ k := by omega
        exact h3 k hk5 (11 ^ k)
  refine ⟨m, fun V _ G hχ => ?_⟩
  classical
  haveI : Fintype V := Fintype.ofFinite V
  by_cases hfree : G.CliqueFree (11 ^ k)
  · let e : Fin (Nat.card V) ≃ V := (Finite.equivFin V).symm
    have hfree' : (G.comap e).CliqueFree (11 ^ k) := by
      have hcont : SimpleGraph.IsContained (G.comap e) G :=
        ⟨(SimpleGraph.Embedding.comap e.toEmbedding G).toCopy⟩
      exact hfree.comap hcont
    have hχ' : (m : ℕ∞) ≤ (G.comap e).chromaticNumber := by
      have hhom : G →g G.comap e :=
        { toFun := e.symm
          map_rel' := fun {u v} huv => by
            simpa [SimpleGraph.comap_adj] using huv }
      exact hχ.trans (SimpleGraph.chromaticNumber_mono_of_hom hhom)
    have hdc' : (k : ℕ∞) ≤ Erdos761.dichromaticNumber (G.comap e) :=
      hm (Nat.card V) (G.comap e) hfree' hχ'
    exact dichromatic_of_comap G e hdc'
  · obtain ⟨e, he, hadj⟩ := cliqueEmbedding_of_not_cliqueFree G k hfree
    unfold Erdos761.dichromaticNumber
    refine le_iInf₂ fun j hj => ?_
    have hkj : k ≤ j := by
      by_contra hle_not
      have hjk : j < k := Nat.lt_of_not_ge hle_not
      have hjlt : j * 4 ^ k < 11 ^ k := by
        have h1' : j * 4 ^ k < k * 4 ^ k :=
          Nat.mul_lt_mul_of_pos_right hjk (by positivity)
        exact lt_trans h1' (pow_bound_11 k)
      exact (clique_power_not_dicolorable G k j hjlt e he hadj) hj
    exact_mod_cast hkj


end OMA.R_Erdos761_erdos_761_parts_i_R2
