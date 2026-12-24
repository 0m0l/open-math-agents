import OMAReductions.R_vizing_independence_critical_graphs_R1

/-!
# Prefix capacities on a cut

Leave the stars at a nonempty part of an independent set uncolored.
At each time t allow at most t edges of each star into a prefix.
The unused edges at each opposite endpoint, together with its already
colored edges, must fit within the remaining palette whenever any
unused edge is present.

The first question asks for feasible cuts separately for each t.
The second asks for compatible choices on a minimal feasible family
of stars. No one-edge increment condition is imposed. Order edges by
entry time, breaking ties arbitrarily. Earlier edges at the star and
later edges at the opposite endpoint together cost strictly less than
the available list size. Opposed preferences give a stable matching
on every subfamily, which lets us spend one color at a time.
-/

namespace OMA.R_vizing_independence_critical_graphs_R1_H2_R3

open Finset OMA.S_vizing_independence_critical_graphs
open scoped Classical

variable {E V P C : Type} [LinearOrder P]

private def Beats (l r : E → V) (p : E → P) (e f : E) : Prop :=
  (l e = l f ∧ p f < p e) ∨ (r e = r f ∧ p e < p f)

private def Separate (l r : E → V) (K : Finset E) : Prop :=
  ∀ e ∈ K, ∀ f ∈ K, e ≠ f → l e ≠ l f ∧ r e ≠ r f

private lemma stable (l r : E → V) (p : E → P) (hp : Function.Injective p)
    (U : Finset E) :
    ∃ K ⊆ U, Separate l r K ∧ ∀ e ∈ U, e ∉ K → ∃ f ∈ K, Beats l r p e f := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    let M := U.filter fun e => ∀ f ∈ U, l e = l f → p e ≤ p f
    have sub : M ⊆ U := filter_subset _ _
    have best (e : E) (he : e ∈ M) := (mem_filter.mp he).2
    by_cases hs : Separate l r M
    · refine ⟨M, sub, hs, ?_⟩
      intro e he hne
      obtain ⟨f, hf, hmin⟩ := exists_min_image (U.filter fun f => l e = l f) p
        ⟨e, mem_filter.mpr ⟨he, rfl⟩⟩
      obtain ⟨hfU, hlf⟩ := mem_filter.mp hf
      have hfM : f ∈ M := mem_filter.mpr ⟨hfU, fun g hg hfg =>
        hmin g (mem_filter.mpr ⟨hg, hlf.trans hfg⟩)⟩
      exact ⟨f, hfM, Or.inl ⟨hlf, lt_of_le_of_ne
        (hmin e (mem_filter.mpr ⟨he, rfl⟩)) (fun h => hne (hp h ▸ hfM))⟩⟩
    have conflict : ∃ e ∈ M, ∃ f ∈ M, r e = r f ∧ p e < p f := by
      unfold Separate at hs
      push Not at hs
      obtain ⟨e, he, f, hf, hne, h⟩ := hs
      have hl : l e ≠ l f := fun hlf => hne (hp (le_antisymm
        (best e he f (sub hf) hlf) (best f hf e (sub he) hlf.symm)))
      have hr := h hl
      rcases lt_or_gt_of_ne (hp.ne hne) with hlt | hlt
      · exact ⟨e, he, f, hf, hr, hlt⟩
      · exact ⟨f, hf, e, he, hr.symm, hlt⟩
    obtain ⟨e, he, f, hf, hr, hlt⟩ := conflict
    obtain ⟨K, hK, hsep, hdom⟩ := ih (U.erase e) (erase_ssubset (sub he))
    refine ⟨K, hK.trans (erase_subset _ _), hsep, ?_⟩
    intro x hx hxK
    by_cases hxe : x = e
    · subst x
      by_cases hfK : f ∈ K
      · exact ⟨f, hfK, Or.inr ⟨hr, hlt⟩⟩
      obtain ⟨g, hg, hfg⟩ := hdom f (mem_erase.mpr
        ⟨fun h => hlt.ne (congrArg p h.symm), sub hf⟩) hfK
      rcases hfg with ⟨hl, hlt'⟩ | ⟨hr', hlt'⟩
      · exact (hlt'.not_ge (best f hf g (mem_erase.mp (hK hg)).2 hl)).elim
      · exact ⟨g, hg, Or.inr ⟨hr.trans hr', hlt.trans hlt'⟩⟩
    exact hdom x (mem_erase.mpr ⟨hxe, hx⟩) hxK

private lemma spend [Nonempty C] (l r : E → V) (p : E → P) (hp : Function.Injective p)
    (U : Finset E) (L : E → Finset C)
    (hb : ∀ e ∈ U, (U.filter (Beats l r p e)).card < (L e).card) :
    ∃ c : E → C, (∀ e ∈ U, c e ∈ L e) ∧
      ∀ e ∈ U, ∀ f ∈ U, e ≠ f → c e = c f → l e ≠ l f ∧ r e ≠ r f := by
  induction U using Finset.strongInductionOn generalizing L with
  | _ U ih =>
    by_cases hu : U.Nonempty
    · obtain ⟨e, he⟩ := hu
      obtain ⟨a, ha⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt (hb e he))
      let D := U.filter fun x => a ∈ L x
      obtain ⟨K, hK, hsep, hdom⟩ := stable l r p hp D
      have hne : K.Nonempty := by
        by_cases h : e ∈ K
        · exact ⟨e, h⟩
        obtain ⟨f, hf, _⟩ := hdom e (mem_filter.mpr ⟨he, ha⟩) h
        exact ⟨f, hf⟩
      have hsub : U \ K ⊂ U := by
        obtain ⟨f, hf⟩ := hne
        exact ⟨sdiff_subset, fun h => (mem_sdiff.mp (h (mem_filter.mp (hK hf)).1)).2 hf⟩
      have hb' : ∀ x ∈ U \ K, ((U \ K).filter (Beats l r p x)).card <
          ((L x).erase a).card := by
        intro x hx
        obtain ⟨hxu, hxk⟩ := mem_sdiff.mp hx
        have hs : (U \ K).filter (Beats l r p x) ⊆ U.filter (Beats l r p x) :=
          filter_subset_filter _ sdiff_subset
        by_cases hax : a ∈ L x
        · obtain ⟨y, hy, hxy⟩ := hdom x (mem_filter.mpr ⟨hxu, hax⟩) hxk
          have hlt := card_lt_card (show (U \ K).filter (Beats l r p x) ⊂
              U.filter (Beats l r p x) from ⟨hs, fun h =>
            (mem_sdiff.mp (mem_filter.mp (h (mem_filter.mpr
              ⟨(mem_filter.mp (hK hy)).1, hxy⟩))).1).2 hy⟩)
          rw [card_erase_of_mem hax]
          have := hb x hxu
          omega
        rw [erase_eq_of_notMem hax]
        exact (card_le_card hs).trans_lt (hb x hxu)
      obtain ⟨c, hc, hproper⟩ := ih _ hsub (fun x => (L x).erase a) hb'
      refine ⟨fun x => if x ∈ K then a else c x, ?_, ?_⟩
      · intro x hx
        dsimp only
        split
        next h => exact (mem_filter.mp (hK h)).2
        next h => exact (mem_erase.mp (hc x (mem_sdiff.mpr ⟨hx, h⟩))).2
      intro x hx y hy hne' heq
      dsimp only at heq
      split at heq <;> split at heq
      · exact hsep x ‹x ∈ K› y ‹y ∈ K› hne'
      · exact ((mem_erase.mp (hc y (mem_sdiff.mpr ⟨hy, ‹y ∉ K›⟩))).1 heq.symm).elim
      · exact ((mem_erase.mp (hc x (mem_sdiff.mpr ⟨hx, ‹x ∉ K›⟩))).1 heq).elim
      · exact hproper x (mem_sdiff.mpr ⟨hx, ‹x ∉ K›⟩) y
          (mem_sdiff.mpr ⟨hy, ‹y ∉ K›⟩) hne' heq
    · exact ⟨fun _ => Classical.arbitrary C, fun x hx => (hu ⟨x,hx⟩).elim,
        fun x hx => (hu ⟨x,hx⟩).elim⟩

/-- The left budget applies to the prefix. The right budget reserves
space for the colors already used outside the cut. -/
private def Fits (l r : E → V) (cost : E → ℕ) (d : ℕ) (U : Finset E)
    (t : ℕ) (F : Finset E) : Prop :=
  F ⊆ U ∧ (∀ x, (F.filter fun f => x = l f).card ≤ t) ∧
  ∀ e ∈ U, e ∉ F → t + ((U \ F).filter fun f => r e = r f).card + cost e ≤ d

private lemma fits_top (l r : E → V) (cost : E → ℕ) (d : ℕ)
    (U F : Finset E) (h : Fits l r cost d U d F) : U ⊆ F := by
  intro e he
  by_contra hout
  apply Nat.not_lt_of_ge (h.2.2 e he hout)
  apply Nat.lt_of_lt_of_le _ (Nat.le_add_right _ _)
  apply Nat.lt_add_of_pos_right
  exact card_pos.mpr ⟨e, mem_filter.mpr ⟨mem_sdiff.mpr ⟨he, hout⟩, rfl⟩⟩

private lemma order_bound [Fintype E] (l r : E → V) (cost : E → ℕ) (d : ℕ)
    (U : Finset E) (F : ℕ → Finset E) (hm : Monotone F)
    (hf : ∀ t, Fits l r cost d U t (F t)) :
    ∃ p : E → Lex (ℕ × Fin (Fintype.card E)), Function.Injective p ∧
      ∀ e ∈ U, (U.filter (Beats l r p e)).card + cost e < d := by
  have allIn (e : E) : ∃ t, e ∈ F t ∨ e ∉ U := by
    by_cases he : e ∈ U
    · refine ⟨d+1, Or.inl ?_⟩
      by_contra h
      have := (hf (d+1)).2.2 e he h
      omega
    exact ⟨0, Or.inr he⟩
  let a := fun e => Nat.find (allIn e)
  let p := fun e => toLex (a e, Fintype.equivFin E e)
  have early (e f : E) (h : p e < p f) : a e ≤ a f := by
    rcases Prod.Lex.lt_iff.mp h with h' | ⟨h', _⟩
    · exact le_of_lt h'
    · exact le_of_eq h'
  have entry (e : E) (he : e ∈ U) : e ∈ F (a e) :=
    (Nat.find_spec (allIn e)).resolve_right (not_not.mpr he)
  have lower (e : E) (t : ℕ) (h : e ∈ F t) : a e ≤ t :=
    Nat.find_min' (allIn e) (Or.inl h)
  refine ⟨p, fun e f h => (Fintype.equivFin E).injective
    (congrArg (fun z => (ofLex z).2) h), ?_⟩
  intro e he
  let A := (F (a e)).filter fun f => l e = l f
  have hea : e ∈ A := mem_filter.mpr ⟨entry e he, rfl⟩
  have hA : A.card ≤ a e := (hf (a e)).2.1 (l e)
  have hpos := card_pos.mpr (show A.Nonempty from ⟨e, hea⟩)
  let t := a e - 1
  have ht : t < a e := by unfold t; omega
  have hen : e ∉ F t := fun h => ht.not_ge (lower e t h)
  let B := (U \ F t).filter fun f => r e = r f
  have heb : e ∈ B := mem_filter.mpr ⟨mem_sdiff.mpr ⟨he, hen⟩, rfl⟩
  have hB : t + B.card + cost e ≤ d := (hf t).2.2 e he hen
  have hposB := card_pos.mpr (show B.Nonempty from ⟨e, heb⟩)
  have sub : U.filter (Beats l r p e) ⊆ A.erase e ∪ B.erase e := by
    intro f h
    obtain ⟨hfu, hbeat⟩ := mem_filter.mp h
    rcases hbeat with ⟨hl, hlt⟩ | ⟨hr, hlt⟩
    · exact mem_union_left _ (mem_erase.mpr ⟨fun h => hlt.ne (congrArg p h),
        mem_filter.mpr ⟨hm (early f e hlt) (entry f hfu), hl⟩⟩)
    · have hn : f ∉ F t := fun h => ht.not_ge ((early e f hlt).trans (lower f t h))
      exact mem_union_right _ (mem_erase.mpr ⟨fun h => hlt.ne (congrArg p h.symm),
        mem_filter.mpr ⟨mem_sdiff.mpr ⟨hfu, hn⟩, hr⟩⟩)
  have hsize := (card_le_card sub).trans (card_union_le _ _)
  rw [card_erase_of_mem hea, card_erase_of_mem heb] at hsize
  unfold t at hB
  omega

variable {n : ℕ} (G : SimpleGraph (Fin n))

private def Touch (e f : G.edgeSet) : Prop :=
  ∃ v, v ∈ (e : Sym2 (Fin n)) ∧ v ∈ (f : Sym2 (Fin n))

private noncomputable def outside (U : Finset G.edgeSet) (e : G.edgeSet) :=
  (univ \ U).filter (Touch G e)

private lemma extend (l r : G.edgeSet → Fin n) (U : Finset G.edgeSet)
    (hne : U.Nonempty) (hd : 0 < G.maxDegree)
    (hside : ∀ e ∈ U, ∀ f ∈ U, Touch G e f → l e = l f ∨ r e = r f)
    (F : ℕ → Finset G.edgeSet) (hm : Monotone F)
    (hf : ∀ t, Fits l r (fun e => (outside G U e).card) G.maxDegree U t (F t))
    (hc : IsCritical G) : False := by
  obtain ⟨p, hp, hbound⟩ := order_bound l r _ _ U F hm hf
  obtain ⟨z, hz⟩ := hne
  obtain ⟨c, hcol⟩ := hc.2.2 _ z.property
  let q (e : G.edgeSet) (he : e ∉ U) : (G.deleteEdges {z.val}).edgeSet :=
    ⟨e.val, by
      rw [SimpleGraph.edgeSet_deleteEdges]
      exact ⟨e.property, fun h => he ((Subtype.ext (Set.mem_singleton_iff.mp h) : e = z).symm ▸ hz)⟩⟩
  let b : G.edgeSet → Fin G.maxDegree := fun e => if h : e ∉ U then c (q e h) else ⟨0, hd⟩
  let L := fun e => ((outside G U e).image b)ᶜ
  have hL : ∀ e ∈ U, (U.filter (Beats l r p e)).card < (L e).card := by
    intro e he
    unfold L
    rw [card_compl, Fintype.card_fin]
    have h := hbound e he
    have hi : ((outside G U e).image b).card ≤ (outside G U e).card := card_image_le
    omega
  let : Nonempty (Fin G.maxDegree) := ⟨⟨0,hd⟩⟩
  obtain ⟨a, ha, hsep⟩ := spend l r p hp U L hL
  have diff (e f : G.edgeSet) (he : e ∈ U) (hf' : f ∉ U) (ht : Touch G e f) :
      a e ≠ b f := by
    intro h
    exact (mem_compl.mp (ha e he)) (mem_image.mpr
      ⟨f, mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hf'⟩, ht⟩, h.symm⟩)
  apply hc.2.1
  refine ⟨fun e => if e ∈ U then a e else b e, ?_⟩
  intro e f hne' ht
  change Touch G e f at ht
  dsimp only
  split <;> split
  · intro h
    have h' := hsep e ‹e ∈ U› f ‹f ∈ U› hne' h
    exact (hside e ‹e ∈ U› f ‹f ∈ U› ht).elim h'.1 h'.2
  · exact diff e f ‹e ∈ U› ‹f ∉ U› ht
  · obtain ⟨v, hv, hw⟩ := ht
    exact (diff f e ‹f ∈ U› ‹e ∉ U› ⟨v,hw,hv⟩).symm
  · unfold b
    rw [dif_pos ‹e ∉ U›, dif_pos ‹f ∉ U›]
    exact hcol _ _ (fun h => hne' (Subtype.ext (congrArg (fun i : (G.deleteEdges {z.val}).edgeSet => i.val) h))) ht

private noncomputable def stars (A : Finset (Fin n)) : Finset G.edgeSet :=
  univ.filter fun e => ∃ v ∈ A, v ∈ (e : Sym2 (Fin n))

private def Profile (A : Finset (Fin n)) (l r : G.edgeSet → Fin n) : Prop :=
  (stars G A).Nonempty ∧
  ∀ e ∈ stars G A, l e ∈ A ∧ r e ∉ A ∧ e.val = s(l e, r e)

private def Test (A : Finset (Fin n)) (l r : G.edgeSet → Fin n)
    (t : ℕ) (F : Finset G.edgeSet) : Prop :=
  Fits l r (fun e => (outside G (stars G A) e).card) G.maxDegree (stars G A) t F

private def Feasible (A : Finset (Fin n)) : Prop :=
  ∃ l r, Profile G A l r ∧ ∀ t ≤ G.maxDegree, ∃ F, Test G A l r t F

/-- Locate a family of stars passing every individual capacity test.
Each test permits a different choice of prefix edges. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsCritical G →
    7 ≤ G.maxDegree → G.maxDegree + 1 ≤ n →
    (∀ v : Fin n, 2 ≤ G.degree v) → G.edgeFinset.card ≤ G.maxDegree * (n / 2) →
    ∀ S : Finset (Fin n), (∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) → n < 2 * S.card →
      ∃ A ⊆ S, Feasible G A

/-- Synchronize individual tests on a minimal feasible family.
This question no longer assumes a large independent set. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsCritical G → 7 ≤ G.maxDegree →
    ∀ A : Finset (Fin n), Feasible G A → (∀ B ⊂ A, ¬ Feasible G B) →
      ∃ l r, Profile G A l r ∧ ∃ F : ℕ → Finset G.edgeSet, Monotone F ∧
        ∀ t ≤ G.maxDegree, Test G A l r t (F t)

theorem main : H1 → H2 → OMA.R_vizing_independence_critical_graphs_R1.H2 := by
  intro h1 h2 n G hc hd hn hmin hsize S hS
  by_contra! hlarge
  obtain ⟨A, hAS, hA⟩ := h1 n G hc hd hn hmin hsize S hS hlarge
  obtain ⟨B, hB, hleast⟩ := exists_min_image (S.powerset.filter (Feasible G)) Finset.card
    ⟨A, mem_filter.mpr ⟨mem_powerset.mpr hAS, hA⟩⟩
  obtain ⟨hBS, hgood⟩ := mem_filter.mp hB
  have hminimal : ∀ D ⊂ B, ¬ Feasible G D := by
    intro D hD h
    exact (card_lt_card hD).not_ge (hleast D (mem_filter.mpr
      ⟨mem_powerset.mpr (hD.1.trans (mem_powerset.mp hBS)), h⟩))
  obtain ⟨l, r, ⟨hne, hor⟩, F, hm, ht⟩ := h2 n G hc hd B hgood hminimal
  have hside : ∀ e ∈ stars G B, ∀ f ∈ stars G B,
      Touch G e f → l e = l f ∨ r e = r f := by
    rintro e he f hf ⟨v, hv, hw⟩
    obtain ⟨hel, her, heq⟩ := hor e he
    obtain ⟨hfl, hfr, hfeq⟩ := hor f hf
    rw [heq, Sym2.mem_iff] at hv
    rw [hfeq, Sym2.mem_iff] at hw
    rcases hv with h | h <;> rcases hw with g | g
    · exact Or.inl (h.symm.trans g)
    · exact (hfr (g ▸ (h.symm ▸ hel : v ∈ B))).elim
    · exact (her (h ▸ (g.symm ▸ hfl : v ∈ B))).elim
    · exact Or.inr (h.symm.trans g)
  refine extend G l r (stars G B) hne (by omega) hside
    (fun t => F (min t G.maxDegree)) (fun _ _ hij => hm (min_le_min_right _ hij)) ?_ hc
  intro t
  by_cases h : t ≤ G.maxDegree
  · rw [min_eq_left h]
    exact ht t h
  rw [min_eq_right (by omega : G.maxDegree ≤ t)]
  have htop := ht G.maxDegree le_rfl
  refine ⟨htop.1, fun x => (htop.2.1 x).trans (by omega), ?_⟩
  intro e he hout
  exact (hout (fits_top _ _ _ _ _ _ htop he)).elim

end OMA.R_vizing_independence_critical_graphs_R1_H2_R3
