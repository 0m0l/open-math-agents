import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H3_R2

namespace OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H3_R2_H2_R1

open OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H3_R2
open Set

/-- Claim 21: the side of a proper cut with at least three vertices has a border of size at least three. -/
def H1 : Prop :=
  Classical.choose densitySpec → Classical.choose oreBoundsSpec →
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Classical.choose minimalSpec G →
    ∀ R : Set V, R ≠ univ → 3 ≤ R.ncard → 3 ≤ (Classical.choose borderSpec G R).ncard

/-- Claims 25–27: use the replacement's noncolorability in the potential comparison.
    The final Ore rigidity clause is supplied separately by Claim 34. -/
def H2 : Prop :=
  Classical.choose densitySpec → Classical.choose oreBoundsSpec →
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Classical.choose minimalSpec G →
    (∀ (R : Set V) (f : (G.induce R).Coloring (Fin 4)),
      ¬ (Classical.choose replaceSpec f).Colorable 4) →
    (∀ R : Set V, R.Nonempty → R ≠ univ →
      Classical.choose rhoSpec G univ + 8 ≤ Classical.choose rhoSpec G R) ∧
    ∀ (R : Set V) (f : (G.induce R).Coloring (Fin 4)), R.Nonempty →
      (Classical.choose rhoSpec G R ≤ 26 → Classical.choose oreSpec (Classical.choose replaceSpec f) →
        Classical.choose completeSpec (Classical.choose replaceSpec f) 5) →
      Classical.choose replacementFactsSpec f

/-- Claims 28–33: edge addition, exclusion of K5 minus an edge, and clusters in K4. -/
def H3 : Prop :=
  Classical.choose densitySpec → Classical.choose oreBoundsSpec →
  Classical.choose tightSubsetsSpec → Classical.choose edgeColoringSpec →
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Classical.choose minimalSpec G →
    (∀ R : Set V, R ≠ univ → 3 ≤ R.ncard → 3 ≤ (Classical.choose borderSpec G R).ncard) →
    (∀ R : Set V, R.Nonempty → R ≠ univ →
      Classical.choose rhoSpec G univ + 8 ≤ Classical.choose rhoSpec G R) →
    let Add := fun (R : Set V) (x y : R) => Classical.choose addSpec (G.induce R) x y
    (∀ R : Set V, R ≠ univ → ∀ x y : R, (Add R x y).Colorable 4) ∧
    (∀ R : Set V, R.ncard = 5 → (G.induce R).edgeSet.ncard ≤ 8) ∧
    (∀ x, Classical.choose degreeSpec G x = 4 → (Classical.choose clusterSpec G x).ncard ≤ 2) ∧
    ∀ Q : Finset V, G.IsClique Q → Q.card = 4 →
      ∀ x ∈ Q, Classical.choose degreeSpec G x = 4 →
        Classical.choose clusterSpec G x = {y ∈ (Q : Set V) | Classical.choose degreeSpec G y = 4}

/-- Claims 34 and 35: Ore rigidity for a color-clique replacement, and the cut bound. -/
def H4 : Prop :=
  Classical.choose densitySpec → Classical.choose splitsSpec → Classical.choose tightSubsetsSpec → Classical.choose oreCliqueSpec →
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Classical.choose minimalSpec G →
    (∀ R : Set V, R ≠ univ → 3 ≤ R.ncard → 3 ≤ (Classical.choose borderSpec G R).ncard) →
    (∀ R : Set V, R ≠ univ → ∀ x y : R,
      (Classical.choose addSpec (G.induce R) x y).Colorable 4) →
    (∀ x, Classical.choose degreeSpec G x = 4 → (Classical.choose clusterSpec G x).ncard ≤ 2) →
    (∀ Q : Finset V, G.IsClique Q → Q.card = 4 →
      ∀ x ∈ Q, Classical.choose degreeSpec G x = 4 →
        Classical.choose clusterSpec G x = {y ∈ (Q : Set V) | Classical.choose degreeSpec G y = 4}) →
    (∀ (R : Set V) (f : (G.induce R).Coloring (Fin 4)),
      R ≠ univ → Classical.choose rhoSpec G R ≤ 26 →
        Classical.choose oreSpec (Classical.choose replaceSpec f) →
        Classical.choose completeSpec (Classical.choose replaceSpec f) 5) ∧
    ∀ R : Set V, Classical.choose sideSpec R → 5 ≤ Classical.choose cutSpec G R Rᶜ

/-- The colors on the active color clique can be renamed to match the original colors. -/
theorem replacement_not_colorable {V : Type} {G : SimpleGraph V} (hG : ¬ G.Colorable 4)
    {R : Set V} (f : (G.induce R).Coloring (Fin 4)) :
    ¬ (Classical.choose replaceSpec f).Colorable 4 := by
  classical
  rw [Classical.choose_spec replaceSpec]
  rintro ⟨g⟩
  let S := Classical.choose colorsSpec f
  let gColor : Fin 4 → Fin 4 := fun c => if hc : c ∈ S then g (.inr ⟨c,hc⟩) else c
  have gInj : Set.InjOn gColor S := by
    intro c hc d hd hcd
    dsimp only [gColor] at hcd
    rw [dif_pos hc, dif_pos hd] at hcd
    by_contra hne
    exact (g.valid (show (⟨c,hc⟩ : S) ≠ ⟨d,hd⟩ from fun h => hne (congrArg Subtype.val h))) hcd
  obtain ⟨e, he⟩ := Set.MapsTo.exists_equiv_extend_of_card_eq
    (t := (Finset.univ : Finset (Fin 4))) (by simp)
    (show S.MapsTo gColor (↑(Finset.univ : Finset (Fin 4))) from by simp [Set.MapsTo]) gInj
  let recolor (c : Fin 4) := e.symm ⟨c, Finset.mem_univ _⟩
  have hRecolor {c d} (h : recolor c = recolor d) : c = d :=
    congrArg Subtype.val (e.symm.injective h)
  have mixed (v : R) (u : ↥(Rᶜ : Set V)) (hvu : G.Adj v u) :
      f v ≠ recolor (g (.inl u)) := by
    have hc : f v ∈ S := by
      dsimp only [S]
      rw [Classical.choose_spec colorsSpec]
      refine ⟨v, ?_, rfl⟩
      rw [Classical.choose_spec borderSpec]
      exact ⟨v.property, u, u.property, hvu⟩
    intro h
    have hh := congrArg (fun c => (e c : Fin 4)) h
    change (e (f v) : Fin 4) = (e (e.symm ⟨g (.inl u), Finset.mem_univ _⟩) : Fin 4) at hh
    rw [Equiv.apply_symm_apply, he _ hc] at hh
    dsimp only [gColor] at hh
    rw [dif_pos hc] at hh
    exact (g.valid (show ∃ z : R, G.Adj z u ∧ f z = f v from ⟨v,hvu,rfl⟩)) hh
  apply hG
  refine ⟨SimpleGraph.Coloring.mk (fun x => if hx : x ∈ R then f ⟨x,hx⟩
    else recolor (g (.inl ⟨x,hx⟩))) ?_⟩
  intro a b hab
  by_cases ha : a ∈ R <;> by_cases hb : b ∈ R
  · simp only [dif_pos ha, dif_pos hb]
    exact f.valid hab
  · simp only [dif_pos ha, dif_neg hb]
    exact mixed ⟨a,ha⟩ ⟨b,hb⟩ hab
  · simp only [dif_neg ha, dif_pos hb]
    exact (mixed ⟨b,hb⟩ ⟨a,ha⟩ hab.symm).symm
  · simp only [dif_neg ha, dif_neg hb]
    exact fun h => g.valid (show G.Adj a b from hab) (hRecolor h)

theorem min_degree_of_critical {V : Type} [Fintype V] {G : SimpleGraph V}
    (hG : Classical.choose criticalSpec G) (v : V) :
    4 ≤ Classical.choose degreeSpec G v := by
  classical
  rw [Classical.choose_spec criticalSpec] at hG
  rw [Classical.choose_spec degreeSpec]
  by_contra! hSmall
  let R := {x : V | x ≠ v}
  have hProper : (⊤ : G.Subgraph).induce R ≠ ⊤ := by
    intro h
    have hv : v ∈ ((⊤ : G.Subgraph).induce R).verts := by rw [h]; trivial
    exact hv rfl
  have hColor := hG.2 _ hProper
  rw [← SimpleGraph.induce_eq_coe_induce_top] at hColor
  obtain ⟨f⟩ := hColor
  let N : Set R := {x | G.Adj v x}
  have hN : N.ncard = (G.neighborSet v).ncard := by
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
    congr 1
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact hu
    · intro hx
      exact ⟨⟨x, Ne.symm (G.ne_of_adj hx)⟩, hx, rfl⟩
  have hUsed : ((f : R → Fin 4) '' N).ncard ≤ N.ncard := Set.ncard_image_le
  have hMissing : f '' N ≠ (univ : Set (Fin 4)) := by
    intro h
    have hCard : (univ : Set (Fin 4)).ncard ≤ N.ncard := h ▸ hUsed
    rw [Set.ncard_univ, Nat.card_fin] at hCard
    omega
  obtain ⟨c, hc⟩ : ∃ c, c ∉ (f : R → Fin 4) '' N := by
    by_contra! hAll
    exact hMissing (Set.eq_univ_of_forall hAll)
  apply hG.1
  refine ⟨SimpleGraph.Coloring.mk (fun x => if h : x ≠ v then f ⟨x,h⟩ else c) ?_⟩
  intro a b hab
  by_cases ha : a = v
  · subst a
    have hb := Ne.symm hab.ne
    simp only [ne_eq, not_true_eq_false, dif_pos hb]
    exact fun h => hc ⟨⟨b,hb⟩, hab, h.symm⟩
  · by_cases hb : b = v
    · subst b
      simp only [dif_pos ha, ne_eq, not_true_eq_false]
      exact fun h => hc ⟨⟨a,ha⟩, hab.symm, h⟩
    · simpa only [dif_pos ha, dif_pos hb] using (f.valid (v := ⟨a,ha⟩) (w := ⟨b,hb⟩) hab)

theorem main : H1 → H2 → H3 → H4 → OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H3_R2.H2 := by
  intro connected potential addEdge rigid density bounds splits tight edgeColor clique V _ G minimum
  have bad := minimum
  rw [Classical.choose_spec minimalSpec, Classical.choose_spec badSpec] at bad
  have critical := bad.1.1
  have critical' := critical
  rw [Classical.choose_spec criticalSpec] at critical'
  have border := connected density bounds V G minimum
  obtain ⟨lower, comparison⟩ := potential density bounds V G minimum
    (fun _ f => replacement_not_colorable critical'.1 f)
  obtain ⟨adding, noAlmostK5, clusterSize, clusterInFour⟩ :=
    addEdge density bounds tight edgeColor V G minimum border lower
  obtain ⟨oreReplacement, cut⟩ := rigid density splits tight clique V G minimum border adding clusterSize clusterInFour
  rw [Classical.choose_spec basicSpec]
  exact ⟨min_degree_of_critical critical, border, lower, adding, noAlmostK5, clusterSize,
    clusterInFour, fun R hNonempty hR f => comparison R f hNonempty (oreReplacement R f hR), cut⟩

end OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H3_R2_H2_R1
