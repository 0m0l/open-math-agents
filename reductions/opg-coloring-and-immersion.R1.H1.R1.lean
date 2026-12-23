import OMAReductions.R_opg_coloring_and_immersion_R1
import Mathlib

-- Credit: @pRizz
/-!
The triangle case follows from a cycle. For the other published small cases,
an induced subgraph minimal among those needing t colors has minimum
degree t-1, and an immersion transfers along the induced inclusion.
-/

namespace OMA.R_opg_coloring_and_immersion_R1_H1_R1

open OMA.S_opg_coloring_and_immersion SimpleGraph Finset
open scoped Classical

private theorem immersion_map {V W : Type} {G : SimpleGraph V} {J : SimpleGraph W}
    (f : G →g J) (hf : Function.Injective f) {t : ℕ}
    (h : ImmersesComplete G t) : ImmersesComplete J t := by
  obtain ⟨phi, hinj, P, paths, disj⟩ := h
  refine ⟨f ∘ phi, hf.comp hinj, fun a b => (P a b).map f, ?_, ?_⟩
  · intro a b hab
    exact (paths a b hab).map hf
  · intro a b c d hab hcd hne
    rw [Walk.edges_map, Walk.edges_map]
    exact (disj a b c d hab hcd hne).map (Sym2.map.injective hf)


private theorem extend_coloring {V : Type*} (G : SimpleGraph V) (S : Finset V)
    {a : V} {k : ℕ} (hdeg : (Finset.filter (G.Adj a) S).card < k)
    (c : (G.induce (↑(S.erase a) : Set V)).Coloring (Fin k)) :
    (G.induce (S : Set V)).Colorable k := by
  classical
  let N := S.filter (G.Adj a)
  let restricted (v : N) : (↑(S.erase a) : Set V) :=
    ⟨v.val, mem_erase.mpr ⟨(mem_filter.mp v.property).2.ne.symm, (mem_filter.mp v.property).1⟩⟩
  let used := N.attach.image (fun v => c (restricted v))
  have hused : used.card < (univ : Finset (Fin k)).card := by
    rw [card_univ, Fintype.card_fin]
    calc
      _ ≤ N.attach.card := card_image_le
      _ = (Finset.filter (G.Adj a) S).card := card_attach
      _ < k := hdeg
  obtain ⟨fresh, _, hfresh⟩ := exists_mem_notMem_of_card_lt_card hused
  let coloring (v : (S : Set V)) : Fin k :=
    if h : v.val = a then fresh else c ⟨v.val, mem_erase.mpr ⟨h, v.property⟩⟩
  refine ⟨Coloring.mk coloring ?_⟩
  intro x y hadj
  change G.Adj x.val y.val at hadj
  by_cases hx : x.val = a
  · have hy : y.val ≠ a := fun h => hadj.ne (hx.trans h.symm)
    have hyN : y.val ∈ N := mem_filter.mpr ⟨y.property, hx ▸ hadj⟩
    have hyUsed : c ⟨y.val, mem_erase.mpr ⟨hy, y.property⟩⟩ ∈ used :=
      mem_image.mpr ⟨⟨y.val, hyN⟩, mem_attach _ _, rfl⟩
    dsimp only [coloring]
    rw [dif_pos hx, dif_neg hy]
    exact fun h => hfresh (h.symm ▸ hyUsed)
  · by_cases hy : y.val = a
    · have hxN : x.val ∈ N := mem_filter.mpr ⟨x.property, hy ▸ hadj.symm⟩
      have hxUsed : c ⟨x.val, mem_erase.mpr ⟨hx, x.property⟩⟩ ∈ used :=
        mem_image.mpr ⟨⟨x.val, hxN⟩, mem_attach _ _, rfl⟩
      dsimp only [coloring]
      rw [dif_neg hx, dif_pos hy]
      exact fun h => hfresh (h ▸ hxUsed)
    · dsimp only [coloring]
      rw [dif_neg hx, dif_neg hy]
      exact c.valid hadj

private theorem exists_degree_core {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (hχ : ((k+1 : ℕ) : ℕ∞) ≤ G.chromaticNumber) :
    ∃ S : Finset V, S.Nonempty ∧ ∀ v ∈ S, k ≤ (Finset.filter (G.Adj v) S).card := by
  classical
  let bad (n : ℕ) := ∃ S : Finset V, S.card = n ∧ ¬ (G.induce (S : Set V)).Colorable k
  have hbad : ∃ n, bad n := by
    refine ⟨Fintype.card V, univ, card_univ, ?_⟩
    rintro ⟨c⟩
    have hc : G.Colorable k :=
      ⟨Coloring.mk (fun v => c ⟨v, mem_univ _⟩) (fun {_ _} he => c.valid he)⟩
    have hcontra : ((k+1 : ℕ) : ℕ∞) ≤ (k : ℕ∞) := hχ.trans hc.chromaticNumber_le
    have : k + 1 ≤ k := by exact_mod_cast hcontra
    omega
  obtain ⟨S, hS, hnocolor⟩ := Nat.find_spec hbad
  have hn : S.Nonempty := by
    by_contra h
    apply hnocolor
    have hs : S = ∅ := not_nonempty_iff_eq_empty.mp h
    let emptyColor (a : (S : Set V)) : Fin k :=
      (notMem_empty a.val (hs ▸ a.property)).elim
    exact ⟨Coloring.mk emptyColor (fun {a _} _ =>
      (notMem_empty a.val (hs ▸ a.property)).elim)⟩
  refine ⟨S, hn, fun v hv => ?_⟩
  by_contra! hvlo
  have hrest : (G.induce (↑(S.erase v) : Set V)).Colorable k := by
    by_contra hnrest
    have hsmall := Nat.find_min' hbad (show bad (S.erase v).card from ⟨S.erase v, rfl, hnrest⟩)
    rw [← hS, card_erase_of_mem hv] at hsmall
    have hpos := card_pos.mpr hn
    omega
  obtain ⟨c⟩ := hrest
  exact hnocolor (extend_coloring G S hvlo c)

private theorem chromatic_of_minimum_degree {k : ℕ}
    (hminimum : ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      Nonempty V → (∀ v, k ≤ (Finset.filter (G.Adj v) univ).card) → ImmersesComplete G (k+1))
    {V : Type} [Fintype V] (G : SimpleGraph V) (hχ : ((k+1 : ℕ) : ℕ∞) ≤ G.chromaticNumber) :
    ImmersesComplete G (k+1) := by
  classical
  obtain ⟨S, hS, hdeg⟩ := exists_degree_core G k hχ
  let J := G.induce (S : Set V)
  have neS : Nonempty (S : Set V) := by
    obtain ⟨v, hv⟩ := hS
    exact ⟨⟨v, hv⟩⟩
  have degree (v : (S : Set V)) : (Finset.filter (J.Adj v) univ).card = (Finset.filter (G.Adj v.val) S).card := by
    let f : (S : Set V) ↪ V := Function.Embedding.subtype _
    have he : ((univ.filter (J.Adj v)).map f) = S.filter (G.Adj v.val) := by
      ext w
      rw [mem_map, mem_filter]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y.property, (mem_filter.mp hy).2⟩
      · rintro ⟨hw, he⟩
        exact ⟨⟨w, hw⟩, mem_filter.mpr ⟨mem_univ _, he⟩, rfl⟩
    have hc := congrArg Finset.card he
    rw [card_map] at hc
    exact hc
  have hJ := hminimum (S : Set V) J neS (fun v => (degree v).symm ▸ hdeg _ v.property)
  let f : J →g G := ⟨Subtype.val, fun {_ _} h => h⟩
  exact immersion_map f Subtype.val_injective hJ


private theorem triangle_of_cycle_prefix {V : Type} {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (q : G.Walk c a)
    (hc : (Walk.cons hab (Walk.cons hbc q)).IsCycle) :
    ImmersesComplete G 3 := by
  have hp : q.IsPath := ((Walk.cons_isCycle_iff _ _).mp hc).1.of_cons
  have hca : c ≠ a := by
    intro he
    have hn : q.Nil := hp.nil_iff_eq.mpr he
    have hzero : q.length = 0 := (Walk.length_eq_zero_iff).2 hn
    have hlen := hc.isCircuit.three_le_length
    simp only [Walk.length_cons, hzero] at hlen
    omega
  have hn := hc.isCircuit.isTrail.edges_nodup
  simp only [Walk.edges_cons, List.nodup_cons, List.mem_cons, not_or] at hn
  obtain ⟨⟨h01, h02⟩, h12, _⟩ := hn
  let points : Fin 3 → V := ![a,b,c]
  let w01 : G.Walk a b := Walk.cons hab Walk.nil
  let w12 : G.Walk b c := Walk.cons hbc Walk.nil
  let P : ∀ i j : Fin 3, G.Walk (points i) (points j) := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i)))
    · exact Fin.cases Walk.nil (Fin.cases w01 (Fin.cases q.reverse (fun j => Fin.elim0 j)))
    · exact Fin.cases w01.reverse (Fin.cases Walk.nil (Fin.cases w12 (fun j => Fin.elim0 j)))
    · exact Fin.cases q (Fin.cases w12.reverse (Fin.cases Walk.nil (fun j => Fin.elim0 j)))
  have hinc : Function.Injective points := by
    intro i j he
    fin_cases i <;> fin_cases j <;> simp [points, hab.ne, hab.ne', hbc.ne, hbc.ne', hca, Ne.symm hca] at he ⊢
  have case_order :
      ∀ i j : Fin 3, i < j → (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by decide
  have hA : w01.edges.Disjoint w12.edges := by
    rw [List.disjoint_left]
    intro e he
    simp only [w01, Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at he
    subst e
    simpa only [w12, Walk.edges_cons, Walk.edges_nil, List.mem_singleton] using h01
  have hB : w01.edges.Disjoint q.reverse.edges := by
    simpa [w01, Walk.edges_cons, Walk.edges_reverse] using h02
  have hC : w12.edges.Disjoint q.reverse.edges := by
    simpa [w12, Walk.edges_cons, Walk.edges_reverse] using h12
  refine ⟨points, hinc, P, ?_, ?_⟩
  · intro i j hij
    rcases case_order i j hij with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · change w01.IsPath
      simp [w01, Walk.isPath_def, hab.ne]
    · exact hp.reverse
    · change w12.IsPath
      simp [w12, Walk.isPath_def, hbc.ne]
  · intro i j x y hij hxy hne
    rcases case_order i j hij with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      rcases case_order x y hxy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      first | exact (hne rfl).elim | exact hA | exact hB | exact hC |
        exact hA.symm | exact hB.symm | exact hC.symm

private theorem immerses_three {V : Type} (G : SimpleGraph V)
    (hχ : ((3 : ℕ) : ℕ∞) ≤ G.chromaticNumber) : ImmersesComplete G 3 := by
  by_contra hno
  have hA : G.IsAcyclic := by
    intro u p hc
    cases p with
    | nil => exact hc.ne_nil rfl
    | cons hab p =>
      cases p with
      | nil => exact hab.ne rfl
      | cons hbc q => exact hno (triangle_of_cycle_prefix hab hbc q hc)
  have hbad : ((3 : ℕ) : ℕ∞) ≤ ((2 : ℕ) : ℕ∞) := hχ.trans hA.colorable_two.chromaticNumber_le
  have : (3 : ℕ) ≤ 2 := by exact_mod_cast hbad
  omega


/-- Dirac's minimum-degree-three case. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Nonempty V →
    (∀ v, 3 ≤ ((univ : Finset V).filter (G.Adj v)).card) → ImmersesComplete G 4

/-- The minimum-degree theorem for the remaining three small complete graphs. -/
def H2 : Prop :=
  ∀ (t : ℕ), 5 ≤ t → t ≤ 7 → ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    Nonempty V → (∀ v, t-1 ≤ ((univ : Finset V).filter (G.Adj v)).card) →
    ImmersesComplete G t

theorem main : H1 → H2 → OMA.R_opg_coloring_and_immersion_R1.H1 := by
  intro hfour hlarge t ht h7 V _ G hχ
  by_cases ht3 : t = 3
  · subst t
    exact immerses_three G hχ
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
  subst t
  by_cases hk3 : k = 3
  · subst k
    exact chromatic_of_minimum_degree (k := 3) hfour G hχ
  · apply chromatic_of_minimum_degree (k := k) _ G hχ
    intro W _ J hW hdeg
    exact hlarge (k+1) (by omega) (by omega) W J hW (by simpa only [Nat.add_sub_cancel] using hdeg)

end OMA.R_opg_coloring_and_immersion_R1_H1_R1
