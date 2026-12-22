import OMAReductions.R_wpc_list_edge_colouring_conjecture_R1

-- Reduction wpc-list-edge-colouring-conjecture.R1.H1.R1 of step wpc-list-edge-colouring-conjecture.R1.H1
-- Credit: @icypeppers

namespace OMA.R_wpc_list_edge_colouring_conjecture_R1_H1_R1

open OMA.S_wpc_list_edge_colouring_conjecture

/-- The simple cubic case. The line graph is connected, the palette is smaller than
the edge set, and each pair of colours appears together in some list. The labels
decompose the edges into three perfect matchings. -/
def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] (ends : E → Sym2 V),
    (∀ e, ¬ (ends e).IsDiag) → Function.Injective ends →
    (∀ e f, Relation.ReflTransGen (Adj ends) e f) →
    (∃ label : E → Fin 3, ∀ v k, ∃! e, v ∈ ends e ∧ label e = k) →
    ∀ L : E → Finset ℕ, (∀ e, (L e).card = 3) →
      (Finset.univ.biUnion L).card < Fintype.card E →
      3 < (Finset.univ.biUnion L).card →
      (∀ a b, (∃ e, a ∈ L e) → (∃ e, b ∈ L e) → ∃ e, a ∈ L e ∧ b ∈ L e) →
      ∃ c : E → ℕ, IsProper ends c ∧ ∀ e, c e ∈ L e

/-- The corresponding cubic problem with a pair of parallel edges. -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] (ends : E → Sym2 V),
    (∀ e, ¬ (ends e).IsDiag) → (∃ e f, e ≠ f ∧ ends e = ends f) →
    (∀ e f, Relation.ReflTransGen (Adj ends) e f) →
    (∃ label : E → Fin 3, ∀ v k, ∃! e, v ∈ ends e ∧ label e = k) →
    ∀ L : E → Finset ℕ, (∀ e, (L e).card = 3) →
      (Finset.univ.biUnion L).card < Fintype.card E →
      3 < (Finset.univ.biUnion L).card →
      (∀ a b, (∃ e, a ∈ L e) → (∃ e, b ∈ L e) → ∃ e, a ∈ L e ∧ b ∈ L e) →
      ∃ c : E → ℕ, IsProper ends c ∧ ∀ e, c e ∈ L e

/-- A largest Hall-deficient family has a complement admitting distinct representatives
outside its palette. This is the Small Pot Lemma of Kierstead and Reed–Sudakov.
Thus only the palette of the deficient family needs to be tested. -/
theorem small_palette {V E : Type} [Fintype E] (ends : E → Sym2 V) (k : ℕ)
    (small : ∀ L : E → Finset ℕ, (∀ e, (L e).card = k) →
      (Finset.univ.biUnion L).card < Fintype.card E →
      ∃ c : E → ℕ, IsProper ends c ∧ ∀ e, c e ∈ L e)
    (L : E → Finset ℕ) (hsize : ∀ e, (L e).card = k) :
    ∃ c : E → ℕ, IsProper ends c ∧ ∀ e, c e ∈ L e := by
  classical
  by_cases hall : ∀ S : Finset E, S.card ≤ (S.biUnion L).card
  · obtain ⟨f, hf, hm⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective L).mp hall
    exact ⟨f, fun _ _ h => hf.ne h.1, hm⟩
  push Not at hall
  let bad := Finset.univ.filter fun S : Finset E => (S.biUnion L).card < S.card
  obtain ⟨T, hT⟩ := hall
  obtain ⟨S, hS, hmax⟩ := bad.exists_max_image Finset.card
    ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩⟩
  let P := S.biUnion L
  have hdef : P.card < S.card := (Finset.mem_filter.mp hS).2
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, ha⟩ := hne
  let short := fun e => if e ∈ S then L e else L a
  have sub (e) : short e ⊆ P := by
    by_cases he : e ∈ S <;> simp only [short, he, if_true, if_false]
    · exact Finset.subset_biUnion_of_mem L he
    · exact Finset.subset_biUnion_of_mem L ha
  obtain ⟨g, hg, hgmem⟩ := small short
    (fun e => by by_cases he : e ∈ S <;> simp [short, he, hsize]) (by
      have h : (Finset.univ.biUnion short).card ≤ P.card :=
        Finset.card_le_card (Finset.biUnion_subset.mpr (fun e _ => sub e))
      exact lt_of_le_of_lt h (lt_of_lt_of_le hdef (Finset.card_le_univ S)))
  let outside := {e : E // e ∉ S}
  let R := fun e : outside => L e.val \ P
  have hhall : ∀ A : Finset outside, A.card ≤ (A.biUnion R).card := by
    intro A
    by_cases hA : A.Nonempty
    · let B := A.map (Function.Embedding.subtype (fun e : E => e ∉ S))
      have dis : Disjoint S B := by
        apply Finset.disjoint_left.mpr
        intro e hes heb
        obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp heb
        exact x.property hes
      have hsum : (S ∪ B).card = S.card + A.card := by
        rw [Finset.card_union_of_disjoint dis, Finset.card_map]
      have hlarge : (S ∪ B).card ≤ ((S ∪ B).biUnion L).card := by
        by_contra! h
        have := hmax (S ∪ B) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have := Finset.card_pos.mpr hA
        omega
      have cover : (S ∪ B).biUnion L ⊆ P ∪ A.biUnion R := by
        intro z hz
        obtain ⟨e, he, hz⟩ := Finset.mem_biUnion.mp hz
        by_cases hp : z ∈ P
        · exact Finset.mem_union_left _ hp
        apply Finset.mem_union_right
        rcases Finset.mem_union.mp he with hes | heb
        · exact (hp (Finset.mem_biUnion.mpr ⟨e, hes, hz⟩)).elim
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp heb
        exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_sdiff.mpr ⟨hz, hp⟩⟩
      have hbound := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp hA]
  obtain ⟨f, hf, hfmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective R).mp hhall
  let c := fun e => if he : e ∈ S then g e else f ⟨e, he⟩
  have mix (e f' : E) (he : e ∈ S) (hf' : f' ∉ S) : c e ≠ c f' := by
    simpa only [c, dif_pos he, dif_neg hf'] using
      (fun eq => (Finset.mem_sdiff.mp (hfmem ⟨f', hf'⟩)).2 (eq ▸ sub e (hgmem e)) :
        g e ≠ f ⟨f', hf'⟩)
  refine ⟨c, ?_, ?_⟩
  · intro e e' h
    by_cases he : e ∈ S <;> by_cases he' : e' ∈ S
    · simpa [c, he, he'] using hg e e' h
    · exact mix e e' he he'
    · exact (mix e' e he' he).symm
    · simpa only [c, dif_neg he, dif_neg he'] using
        hf.ne (fun eq => h.1 (congrArg Subtype.val eq) : (⟨e, he⟩ : outside) ≠ ⟨e', he'⟩)
  · intro e
    by_cases he : e ∈ S
    · simpa [c, he, short] using hgmem e
    · simpa [c, he] using (Finset.mem_sdiff.mp (hfmem ⟨e, he⟩)).1

/-- If two colours never occur together, identifying them leaves every list the same
size. Any colouring of the new lists lifts, because equal original colours have equal
images. Induct on the total number of colours. -/
theorem merge_colours {V E : Type} [Fintype E] (D : E → Sym2 V) (k : ℕ)
    (solve : ∀ K : E → Finset ℕ, (∀ e, (K e).card = k) →
      (Finset.univ.biUnion K).card < Fintype.card E →
      (∀ a b, (∃ e, a ∈ K e) → (∃ e, b ∈ K e) → ∃ e, a ∈ K e ∧ b ∈ K e) →
      ∃ c : E → ℕ, IsProper D c ∧ ∀ e, c e ∈ K e)
    (K : E → Finset ℕ) (hK : ∀ e, (K e).card = k)
    (hsmall : (Finset.univ.biUnion K).card < Fintype.card E) :
    ∃ c : E → ℕ, IsProper D c ∧ ∀ e, c e ∈ K e := by
  classical
  generalize hm : (Finset.univ.biUnion K).card = m
  induction m using Nat.strong_induction_on generalizing K with
  | h m ih =>
    by_cases together : ∀ a b, (∃ e, a ∈ K e) → (∃ e, b ∈ K e) →
        ∃ e, a ∈ K e ∧ b ∈ K e
    · exact solve K hK hsmall together
    push Not at together
    obtain ⟨a, b, ⟨ea, ha⟩, ⟨eb, hb⟩, apart⟩ := together
    have hab : a ≠ b := by rintro rfl; exact apart ea ha ha
    let q := fun x : ℕ => if x = a then b else x
    let J := fun e => (K e).image q
    have hJ (e) : (J e).card = k := by
      refine (Finset.card_image_of_injOn ?_).trans (hK e)
      intro x hx y hy eq
      by_cases hxa : x = a <;> by_cases hya : y = a
      · exact hxa.trans hya.symm
      · subst x
        have hby : b = y := by simpa [q, hya] using eq
        exact (apart e hx (hby ▸ hy)).elim
      · subst y
        have hxb : x = b := by simpa [q, hxa] using eq
        exact (apart e hy (hxb ▸ hx)).elim
      · simpa [q, hxa, hya] using eq
    let P := Finset.univ.biUnion K
    have inside {e x} (hx : x ∈ K e) : x ∈ P :=
      Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, hx⟩
    have fewer : (Finset.univ.biUnion J).card < P.card := by
      apply lt_of_le_of_lt _ (Finset.card_erase_lt_of_mem (inside ha))
      apply Finset.card_le_card
      apply Finset.biUnion_subset.mpr
      intro e _ x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      by_cases hya : y = a
      · simpa [q, hya] using Finset.mem_erase.mpr ⟨hab.symm, inside hb⟩
      · simpa [q, hya] using Finset.mem_erase.mpr ⟨hya, inside hy⟩
    obtain ⟨g, hg, hmem⟩ := ih _ (hm ▸ fewer) J hJ (fewer.trans hsmall) rfl
    have lift (e) : ∃ x ∈ K e, q x = g e := Finset.mem_image.mp (hmem e)
    choose f hf hq using lift
    exact ⟨f, fun e e' h eq => hg e e' h
      ((hq e).symm.trans ((congrArg q eq).trans (hq e'))), hf⟩

/-- On a connected cubic component, apply the palette reductions. When the palette
has only three colours all lists agree, so the three matchings give the colouring. -/
theorem connected_cubic {V F : Type} [Fintype V] [Fintype F] (D : F → Sym2 V)
    (hloop : ∀ e, ¬ (D e).IsDiag) (hconn : ∀ e f, Relation.ReflTransGen (Adj D) e f)
    (label : F → Fin 3) (matchings : ∀ v k, ∃! e, v ∈ D e ∧ label e = k)
    (h₁ : H1) (h₂ : H2) (K : F → Finset ℕ) (hK : ∀ e, (K e).card = 3) :
    ∃ c : F → ℕ, IsProper D c ∧ ∀ e, c e ∈ K e := by
  classical
  have lists_small : ∀ K : F → Finset ℕ, (∀ e, (K e).card = 3) →
      (Finset.univ.biUnion K).card < Fintype.card F →
      ∃ c : F → ℕ, IsProper D c ∧ ∀ e, c e ∈ K e := by
    apply merge_colours D 3
    intro K hK hs together
    let P := Finset.univ.biUnion K
    by_cases large : 3 < P.card
    · by_cases hinj : Function.Injective D
      · exact h₁ _ _ D hloop hinj hconn ⟨label, matchings⟩ K hK hs large together
      have hpar : ∃ e f, e ≠ f ∧ D e = D f := by
        by_contra! h
        apply hinj
        intro e f hef
        by_contra hne
        exact h e f hne hef
      exact h₂ _ _ D hloop hpar hconn ⟨label, matchings⟩ K hK hs large together
    · have same (e : F) : K e = P := Finset.eq_of_subset_of_card_le
        (Finset.subset_biUnion_of_mem K (Finset.mem_univ e)) (by rw [hK]; omega)
      obtain ⟨e₀⟩ := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hs)
      let colors := (P.equivFinOfCardEq ((same e₀) ▸ hK e₀)).symm
      refine ⟨fun e => (colors (label e)).val, ?_, fun e => by rw [same e]; exact (colors (label e)).property⟩
      rintro e f ⟨hne, v, he, hf⟩ eq
      have hl : label e = label f := colors.injective (Subtype.ext eq)
      obtain ⟨w, _, hw⟩ := matchings v (label f)
      exact hne ((hw e ⟨he, hl⟩).trans (hw f ⟨hf, rfl⟩).symm)
  exact small_palette D 3 lists_small K hK

/-- Each edge component inherits all three perfect matchings on its incident
vertices. Colour the components independently using their own lists. -/
theorem colour_components {V F : Type} [Fintype V] [Fintype F] (D : F → Sym2 V)
    (hloop : ∀ e, ¬ (D e).IsDiag) (label : F → Fin 3)
    (matchings : ∀ v k, ∃! e, v ∈ D e ∧ label e = k) (h₁ : H1) (h₂ : H2)
    (K : F → Finset ℕ) (hK : ∀ e, (K e).card = 3) :
    ∃ c : F → ℕ, IsProper D c ∧ ∀ e, c e ∈ K e := by
  classical
  let G : SimpleGraph F := {
    Adj := Adj D
    symm := ⟨fun e f ⟨hne, v, he, hf⟩ => ⟨hne.symm, v, hf, he⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }
  have localSol (C : G.ConnectedComponent) : ∃ g : F → ℕ,
      (∀ e ∈ C.supp, ∀ f ∈ C.supp, Adj D e f → g e ≠ g f) ∧
      ∀ e ∈ C.supp, g e ∈ K e := by
    let W := {v : V // ∃ e : C, v ∈ D e.val}
    have inc (e : C) (v : V) (hv : v ∈ D e.val) : ∃ f : C, v ∈ D f.val := ⟨e,hv⟩
    let d : C → Sym2 W := fun e => (D e.val).pmap (fun v h => ⟨v,h⟩) (inc e)
    have mem (v : W) (e : C) : v ∈ d e ↔ v.val ∈ D e.val := by
      simp only [d, Sym2.mem_pmap_iff]
      exact ⟨fun ⟨a, ha, eq⟩ => (congrArg Subtype.val eq).symm ▸ ha,
        fun hv => ⟨v.val, hv, Subtype.ext rfl⟩⟩
    have loop (e : C) : ¬ (d e).IsDiag := by
      have eq : (d e).map Subtype.val = D e.val := by
        ext v
        rw [Sym2.mem_map]
        exact ⟨fun ⟨w, hw, h⟩ => h ▸ (mem w e).1 hw,
          fun hv => ⟨⟨v,inc e v hv⟩, (mem _ e).2 hv, rfl⟩⟩
      exact fun h => hloop e.val (eq ▸ h.map (f := Subtype.val))
    have adj {e f : C} (h : G.Adj e.val f.val) : Adj d e f := by
      obtain ⟨hne, v, he, hf⟩ := h
      let w : W := ⟨v,inc e v he⟩
      exact ⟨fun eq => hne (congrArg Subtype.val eq), w, (mem w e).2 he, (mem w f).2 hf⟩
    have conn (e f : C) : Relation.ReflTransGen (Adj d) e f := by
      have reach := (C.toSimpleGraph.reachable_iff_reflTransGen e f).1
        (C.reachable_toSimpleGraph e.property f.property)
      exact Relation.ReflTransGen.mono (fun _ _ h => adj h) e f reach
    have componentMatching (v : W) (k : Fin 3) : ∃! e : C, v ∈ d e ∧ label e.val = k := by
      obtain ⟨e, ⟨hv, hk⟩, unique⟩ := matchings v.val k
      obtain ⟨a, ha⟩ := v.property
      have he : e ∈ C.supp := by
        by_cases eq : a.val = e
        · exact eq ▸ a.property
        · exact C.mem_supp_of_adj_mem_supp a.property ⟨eq, v.val, ha, hv⟩
      exact ⟨⟨e,he⟩, ⟨(mem _ _).2 hv, hk⟩, fun f hf =>
        Subtype.ext (unique f.val ⟨(mem _ _).1 hf.1, hf.2⟩)⟩
    obtain ⟨g, prop, uses⟩ := connected_cubic d loop conn (fun e => label e.val)
      componentMatching h₁ h₂ (fun e => K e.val) (fun e => hK e.val)
    refine ⟨fun e => if he : e ∈ C.supp then g ⟨e,he⟩ else 0, ?_, ?_⟩
    · intro e he f hf hef
      simpa only [dif_pos he, dif_pos hf] using
        prop ⟨e,he⟩ ⟨f,hf⟩ (adj hef)
    · intro e he
      simpa only [dif_pos he] using uses ⟨e,he⟩
  choose g prop uses using localSol
  refine ⟨fun e => g (G.connectedComponentMk e) e, ?_, fun e => uses _ e rfl⟩
  intro e f h
  have heq := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
    (show G.Adj e f from h)
  change g (G.connectedComponentMk e) e ≠ g (G.connectedComponentMk f) f
  rw [← heq]
  exact prop _ e rfl f heq.symm h

/-- Complete a partial three-matching decomposition. Each missing incidence is filled
with a single edge between corresponding vertices of two copies. -/
theorem cubic_completion {V E : Type} [Fintype V] [Fintype E] (ends : E → Sym2 V)
    (loopless : ∀ e, ¬ (ends e).IsDiag) (col : E → Fin 3)
    (proper : ∀ e f, Adj ends e f → col e ≠ col f)
    (L : E → Finset ℕ) (hL : ∀ e, (L e).card = 3) (h₁ : H1) (h₂ : H2) :
    ∃ c : E → ℕ, IsProper ends c ∧ ∀ e, c e ∈ L e := by
  classical
  let Missing := {p : V × Fin 3 // ¬ ∃ e, p.1 ∈ ends e ∧ col e = p.2}
  let F := (Bool × E) ⊕ Missing
  let D : F → Sym2 (Bool × V) := Sum.elim
    (fun be => (ends be.2).map (Prod.mk be.1))
    (fun p => s((false, p.val.1), (true, p.val.1)))
  let label : F → Fin 3 := Sum.elim (fun be => col be.2) (fun p => p.val.2)
  have copy_mem (b d : Bool) (v : V) (e : E) :
      (b,v) ∈ D (.inl (d,e)) ↔ d = b ∧ v ∈ ends e := by
    change (b,v) ∈ (ends e).map (Prod.mk d) ↔ _
    simp [Sym2.mem_map, Prod.mk.injEq, and_comm]
  have twin_mem (b : Bool) (v : V) (p : Missing) :
      (b,v) ∈ D (.inr p) ↔ v = p.val.1 := by
    cases b <;> simp [D, Sym2.mem_iff]
  have hloop : ∀ e, ¬ (D e).IsDiag := by
    rintro (⟨b,e⟩ | p)
    · exact fun h => loopless e ((Sym2.isDiag_map (f := Prod.mk b)
        (fun _ _ eq => congrArg Prod.snd eq)).mp h)
    · simp [D, Sym2.mk_isDiag_iff]
  have matchings : ∀ v k, ∃! e, v ∈ D e ∧ label e = k := by
    rintro ⟨b,v⟩ k
    by_cases has : ∃ e, v ∈ ends e ∧ col e = k
    · obtain ⟨e, hv, hk⟩ := has
      refine ⟨.inl (b,e), ⟨(copy_mem ..).2 ⟨rfl, hv⟩, hk⟩, ?_⟩
      rintro (⟨d,f⟩ | p) ⟨hm, heq⟩
      · obtain ⟨rfl, hvf⟩ := (copy_mem ..).1 hm
        have hfe : f = e := by
          by_contra h
          exact proper f e ⟨h, v, hvf, hv⟩ (heq.trans hk.symm)
        subst f
        rfl
      · have hp := (twin_mem ..).1 hm
        exact (p.property ⟨e, hp ▸ hv, hk.trans heq.symm⟩).elim
    · let p : Missing := ⟨(v,k), has⟩
      refine ⟨.inr p, ⟨(twin_mem ..).2 rfl, rfl⟩, ?_⟩
      rintro (⟨d,f⟩ | q) ⟨hm, heq⟩
      · exact (has ⟨f, ((copy_mem ..).1 hm).2, heq⟩).elim
      · apply congrArg Sum.inr
        exact Subtype.ext (Prod.ext ((twin_mem ..).1 hm).symm heq)
  let K : F → Finset ℕ := Sum.elim (fun be => L be.2) (fun _ => Finset.range 3)
  obtain ⟨g, hg, hmem⟩ := colour_components D hloop label matchings h₁ h₂ K (by
    rintro (⟨b,e⟩ | p)
    · exact hL e
    · exact Finset.card_range 3)
  refine ⟨fun e => g (.inl (false,e)), ?_, fun e => hmem (.inl (false,e))⟩
  rintro e f ⟨hne, v, hv, hw⟩
  exact hg _ _ ⟨fun eq => hne (congrArg Prod.snd (Sum.inl.inj eq)),
    (false,v), (copy_mem ..).2 ⟨rfl,hv⟩, (copy_mem ..).2 ⟨rfl,hw⟩⟩

theorem main : H1 → H2 → OMA.R_wpc_list_edge_colouring_conjecture_R1.H1 := by
  classical
  intro h₁ h₂ V E _ ends loopless _ _ hχ _ L hL
  have hnonempty : {k : ℕ | ∃ c : E → ℕ, IsProper ends c ∧ ∀ e, c e < k}.Nonempty := by
    let idx := Fintype.equivFin E
    exact ⟨Fintype.card E, fun e => (idx e).val,
      fun _ _ h eq => h.1 (idx.injective (Fin.ext eq)), fun e => (idx e).isLt⟩
  obtain ⟨col, hc, hlt⟩ := Nat.sInf_mem hnonempty
  have h3 (e) : col e < 3 := by
    rw [← hχ]
    exact hlt e
  let support := Finset.univ.biUnion fun e => (ends e).toFinset
  have hs (e : E) (v : V) (hv : v ∈ ends e) : v ∈ support :=
    Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, Sym2.mem_toFinset.mpr hv⟩
  let D : E → Sym2 (↥support) := fun e => (ends e).pmap (fun v h => ⟨v,h⟩) (hs e)
  have mem (v : ↥support) (e : E) : v ∈ D e ↔ v.val ∈ ends e := by
    simp [D, Sym2.mem_pmap_iff, Subtype.ext_iff]
  have hloop (e : E) : ¬ (D e).IsDiag := by
    intro hd
    have hd' := hd.map (f := Subtype.val)
    have eq : (D e).map Subtype.val = ends e := by
      ext v
      rw [Sym2.mem_map]
      exact ⟨fun ⟨w, hw, h⟩ => h ▸ (mem w e).1 hw,
        fun hv => ⟨⟨v,hs e v hv⟩, (mem _ e).2 hv, rfl⟩⟩
    exact loopless e (eq ▸ hd')
  obtain ⟨c, hp, hm⟩ := cubic_completion D hloop (fun e => ⟨col e, h3 e⟩)
    (by rintro e f ⟨hne, v, hv, hw⟩ eq
        exact hc e f ⟨hne, v.val, (mem _ _).1 hv, (mem _ _).1 hw⟩ (congrArg Fin.val eq))
    L (fun e => (hL e).trans hχ) h₁ h₂
  refine ⟨c, ?_, hm⟩
  rintro e f ⟨hne, v, hv, hw⟩
  let w : ↥support := ⟨v,hs e v hv⟩
  exact hp e f ⟨hne, w, (mem w e).2 hv, (mem w f).2 hw⟩

end OMA.R_wpc_list_edge_colouring_conjecture_R1_H1_R1
