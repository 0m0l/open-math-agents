import OMAReductions.R_HajosConjecture_hajos_conjecture_variants_five_six_R1

/-!
Delete any vertex whose degree is less than `k - 1`. Every coloring of
the smaller graph with `k - 1` colors would extend, so the smaller graph
still has chromatic number at least `k`. It stays clique-free, and a
subdivision found there is also a subdivision in the original graph.
-/

namespace OMA.R_HajosConjecture_hajos_conjecture_variants_five_six_R1_H2_R1

open SimpleGraph HajosConjecture

private theorem liftSubdivision {V W U : Type}
    {H : SimpleGraph U} {J : SimpleGraph W} {G : SimpleGraph V}
    (e : J →g G) (he : Function.Injective e) (h : ContainsSubdivision H J) :
    ContainsSubdivision H G := by
  obtain ⟨f, P, M⟩ := h
  let Q : ∀ a b, H.Adj a b → G.Walk (e (f a)) (e (f b)) :=
    fun a b hab => (P a b hab).map e
  have hInside (a b) (hab : H.Adj a b) :
      (Q a b hab).support.tail.dropLast = ((P a b hab).support.tail.dropLast).map e := by
    simp only [Q, Walk.support_map, List.map_tail, List.map_dropLast]
  refine ⟨e ∘ f, Q, ⟨he.comp M.injective, ?_, ?_, ?_⟩⟩
  · intro a b hab
    exact (Walk.isPath_map_iff_of_injective (f := e) he).mpr (M.isPath a b hab)
  · intro a b hab x hx
    rw [hInside] at hx
    obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hx
    rintro ⟨z, hz⟩
    exact M.internal_avoid a b hab y hy ⟨z, he (hz.trans hyx.symm)⟩
  · intro a b hab c d hcd hEdges x hx
    rw [hInside] at hx
    obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hx
    intro hx'
    rw [hInside] at hx'
    obtain ⟨z, hz, hzx⟩ := List.mem_map.mp hx'
    exact M.internal_disjoint a b hab c d hcd hEdges y hy
      ((he (hzx.trans hyx.symm)) ▸ hz)

private theorem extendColoring {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) {r : ℕ}
    (hdeg : G.degree v < r)
    (C : (G.induce {w : V | w ≠ v}).Coloring (Fin r)) : G.Colorable r := by
  classical
  let used : Finset (Fin r) := (G.neighborFinset v).attach.image fun w =>
    C ⟨w.val, (G.ne_of_adj ((mem_neighborFinset G v w.val).mp w.property)).symm⟩
  have hcard : used.card ≤ G.degree v := by
    calc
      used.card ≤ (G.neighborFinset v).attach.card := Finset.card_image_le
      _ = G.degree v := by rw [Finset.card_attach, card_neighborFinset_eq_degree]
  obtain ⟨unused, hu⟩ : ∃ t : Fin r, t ∉ used := by
    by_contra! h
    have hAll : used = Finset.univ := Finset.eq_univ_of_forall h
    rw [hAll, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  let color (w : V) : Fin r := if h : w = v then unused else C ⟨w, h⟩
  have hAt (w : V) (hvw : G.Adj v w) : color v ≠ color w := by
    have hne : w ≠ v := (G.ne_of_adj hvw).symm
    have hwu : C ⟨w, hne⟩ ∈ used := by
      refine Finset.mem_image.mpr ⟨⟨w, (mem_neighborFinset G v w).mpr hvw⟩, ?_, rfl⟩
      exact Finset.mem_attach _ _
    intro heq
    simp only [color, dif_pos rfl, dif_neg hne] at heq
    exact hu (heq.symm ▸ hwu)
  refine ⟨Coloring.mk color ?_⟩
  intro u w huw
  by_cases hu : u = v
  · subst u
    exact hAt w huw
  · by_cases hw : w = v
    · subst w
      exact (hAt u huw.symm).symm
    · have hJ : (G.induce {x : V | x ≠ v}).Adj ⟨u, hu⟩ ⟨w, hw⟩ := huw
      simpa only [color, dif_neg hu, dif_neg hw] using C.valid hJ

/-- The five-color case with minimum degree at least four. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (5 : ℕ∞) ≤ G.chromaticNumber → G.CliqueFree 5 → (∀ v, 4 ≤ G.degree v) →
    ContainsSubdivision (completeGraph (Fin 5)) G

/-- The six-color case with minimum degree at least five. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (6 : ℕ∞) ≤ G.chromaticNumber → G.CliqueFree 6 → (∀ v, 5 ≤ G.degree v) →
    ContainsSubdivision (completeGraph (Fin 6)) G

theorem main : H1 → H2 → OMA.R_HajosConjecture_hajos_conjecture_variants_five_six_R1.H2 := by
  classical
  intro five six V _ G k hk hchi hclique
  have hkpos : 1 ≤ k := by rcases hk with h | h <;> omega
  have hklt : ((k - 1 : ℕ) : ℕ∞) < (k : ℕ∞) :=
    ENat.natCast_lt_natCast.mpr (by omega)
  have solve : ∀ m : ℕ, ∀ {W : Type} [Fintype W] (J : SimpleGraph W),
      Fintype.card W = m → (k : ℕ∞) ≤ J.chromaticNumber → J.CliqueFree k →
      ContainsSubdivision (completeGraph (Fin k)) J := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro W _ J hm hJ hClique
      by_cases hg : ∀ v, k - 1 ≤ J.degree v
      · rcases hk with rfl | rfl
        · exact five J hJ hClique hg
        · exact six J hJ hClique hg
      · push Not at hg
        obtain ⟨v, hv⟩ := hg
        let S : Set W := {w | w ≠ v}
        let K := J.induce S
        have hK : (k : ℕ∞) ≤ K.chromaticNumber := by
          have hNo : ¬ K.Colorable (k - 1) := by
            rintro ⟨C⟩
            have he := (extendColoring J v hv C).chromaticNumber_le
            exact (not_lt_of_ge hJ) (he.trans_lt hklt)
          have hlt : ((k - 1 : ℕ) : ℕ∞) < K.chromaticNumber :=
            lt_of_not_ge (fun h => hNo (chromaticNumber_le_iff_colorable.mp h))
          have hle := Order.add_one_le_of_lt hlt
          rwa [← Nat.cast_add_one, Nat.sub_add_cancel hkpos] at hle
        have hkc : K.CliqueFree k := by
          refine (cliqueFree_induce_iff J S k).mpr ?_
          intro t _
          exact hClique t
        have hsmall : Fintype.card S < m := by
          rw [← hm]
          exact Fintype.card_subtype_lt (p := fun w : W => w ≠ v) (fun h => h rfl)
        let inc : K →g J := ⟨Subtype.val, fun h => h⟩
        exact liftSubdivision inc Subtype.val_injective
          (ih (Fintype.card S) hsmall K rfl hK hkc)
  exact solve (Fintype.card V) G rfl hchi hclique

end OMA.R_HajosConjecture_hajos_conjecture_variants_five_six_R1_H2_R1
