import OMAStatements.S_mo_380218

open OMA.S_mo_380218
open SimpleGraph

namespace OMA.P_mo_380218

open Classical

/-! ### Basic utilities -/

noncomputable def toFiniteGraph {V : Type*} [Fintype V] (G : SimpleGraph V) : FiniteGraph where
  order := Fintype.card V
  graph :=
    { Adj := fun a b => G.Adj ((Fintype.equivFin V).symm a) ((Fintype.equivFin V).symm b)
      symm := ⟨fun _ _ h => G.adj_symm h⟩
      loopless := ⟨fun _ h => G.loopless.irrefl _ h⟩ }

noncomputable def toFiniteGraphIso {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (toFiniteGraph G).graph ≃g G where
  toEquiv := (Fintype.equivFin V).symm
  map_rel_iff' := Iff.rfl

lemma degree_eq_card_neighborFinset (G : FiniteGraph) (u : Fin G.order) :
    degree G u = (Finset.univ.filter (G.graph.Adj u)).card := by
  unfold OMA.S_mo_380218.degree
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

lemma degree_iso {G H : FiniteGraph} (e : G.graph ≃g H.graph) (u : Fin G.order) :
    degree H (e u) = degree G u := by
  unfold OMA.S_mo_380218.degree
  symm
  refine Nat.card_congr ?_
  exact
    { toFun := fun ⟨w, hw⟩ => ⟨e w, e.map_rel_iff.mpr hw⟩
      invFun := fun ⟨w, hw⟩ => ⟨e.symm w, by
        have h1 : H.graph.Adj (e u) (e (e.symm w)) := by simpa using hw
        exact e.map_rel_iff.mp h1⟩
      left_inv := fun ⟨w, _⟩ => by ext1; simp
      right_inv := fun ⟨w, _⟩ => by ext1; simp }

lemma degree_le_of_embedding {G H : FiniteGraph} (e : G.graph ↪g H.graph) (u : Fin G.order) :
    degree G u ≤ degree H (e u) := by
  unfold OMA.S_mo_380218.degree
  refine Nat.card_le_card_of_injective
    (f := fun (x : G.graph.neighborSet u) => (⟨e x.1, e.map_rel_iff.mpr x.2⟩ : H.graph.neighborSet (e u))) ?_
  intro x y h
  ext1
  exact e.injective (congrArg Subtype.val h)

lemma isSubdivision_iso_left {H S S' : FiniteGraph} (h : IsSubdivision H S)
    (e : S'.graph ≃g S.graph) : IsSubdivision H S' :=
  Relation.ReflTransGen.head (Or.inr ⟨e⟩) h

lemma isSubdivision_iso_right {H H' S : FiniteGraph} (h : IsSubdivision H S)
    (e : H.graph ≃g H'.graph) : IsSubdivision H' S :=
  Relation.ReflTransGen.tail h (Or.inr ⟨e⟩)

lemma isInducedMinor_iso_left {H G G' : FiniteGraph} (h : IsInducedMinor H G)
    (e : G.graph ≃g G'.graph) : IsInducedMinor H G' :=
  Relation.ReflTransGen.head (Or.inr ⟨e.toEmbedding⟩) h

lemma isInducedMinor_iso_right {H H' G : FiniteGraph} (h : IsInducedMinor H G)
    (e : H'.graph ≃g H.graph) : IsInducedMinor H' G :=
  Relation.ReflTransGen.tail h (Or.inr ⟨e.toEmbedding⟩)

lemma isInducedTopologicalMinor_refl (H : FiniteGraph) :
    IsInducedTopologicalMinor H H.graph :=
  ⟨H, Relation.ReflTransGen.refl, ⟨SimpleGraph.Embedding.refl⟩⟩

lemma isInducedTopologicalMinor_of_embedding {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    {H : FiniteGraph} (hm : IsInducedTopologicalMinor H G) (e : G ↪g G') :
    IsInducedTopologicalMinor H G' := by
  rcases hm with ⟨S, hsub, ⟨emb⟩⟩
  exact ⟨S, hsub, ⟨emb.trans e⟩⟩

/-! ### ContractEdge and Contraction lemmas -/

lemma contractEdge_order {G H : FiniteGraph} {u v : Fin G.order}
    (hc : ContractEdge G H u v) : G.order = H.order + 1 := by
  rcases hc with ⟨hadj, f, hsurj, hker, _⟩
  have huv : u ≠ v := G.graph.ne_of_adj hadj
  have hbij : Function.Bijective (fun x : {x : Fin G.order // x ≠ v} => f x.1) := by
    constructor
    · intro x y hxy
      ext1
      rcases (hker x.1 y.1).mp hxy with h | ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h
      · exact (y.2 h2).elim
      · exact (x.2 h1).elim
    · intro a
      rcases hsurj a with ⟨x, rfl⟩
      by_cases hxv : x = v
      · refine ⟨⟨u, huv⟩, ?_⟩
        subst x
        exact (hker u v).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact ⟨⟨x, hxv⟩, rfl⟩
  have hcard : Fintype.card {x : Fin G.order // x ≠ v} = H.order := by
    rw [Fintype.card_of_bijective hbij, Fintype.card_fin]
  have hcard2 : Fintype.card {x : Fin G.order // x ≠ v} + 1 = G.order := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
    have hpos : 0 < G.order := Fin.pos v
    omega
  omega

lemma contractEdge_iso {G G' H H' : FiniteGraph} {u v : Fin G.order}
    (hc : ContractEdge G H u v) (eG : G.graph ≃g G'.graph) (eH : H.graph ≃g H'.graph) :
    ContractEdge G' H' (eG u) (eG v) := by
  rcases hc with ⟨hadj, f, hsurj, hker, hmap⟩
  refine ⟨eG.map_rel_iff.mpr hadj, fun x => eH (f (eG.symm x)), ?_, ?_, ?_⟩
  · intro a
    rcases hsurj (eH.symm a) with ⟨x, hx⟩
    exact ⟨eG x, by simp [hx]⟩
  · intro x y
    rw [eH.injective.eq_iff, hker]
    constructor
    · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · left; exact eG.symm.injective h
      · right; left; exact ⟨by rw [← h1]; simp, by rw [← h2]; simp⟩
      · right; right; exact ⟨by rw [← h1]; simp, by rw [← h2]; simp⟩
    · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · left; rfl
      · right; left; simp
      · right; right; simp
  · intro a b
    rw [← eH.symm.map_rel_iff, hmap]
    constructor
    · rintro ⟨hne, x, y, hx, hy, hxy⟩
      refine ⟨fun h => hne (by rw [h]), eG x, eG y, ?_, ?_, eG.map_rel_iff.mpr hxy⟩
      · simp [hx]
      · simp [hy]
    · rintro ⟨hne, x, y, hx, hy, hxy⟩
      refine ⟨fun h => hne (eH.symm.injective h), eG.symm x, eG.symm y, ?_, ?_,
        eG.symm.map_rel_iff.mpr hxy⟩
      · rw [← hx]; simp
      · rw [← hy]; simp

lemma contraction_order {G H : FiniteGraph} (hc : Contraction G H) : G.order = H.order + 1 := by
  rcases hc with ⟨u, v, h⟩
  exact contractEdge_order h

noncomputable def contractGraph (G : FiniteGraph) (u v : Fin G.order) (hadj : G.graph.Adj u v) :
    FiniteGraph := by
  let S := {x : Fin G.order // x ≠ v}
  let e : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
  let f : Fin G.order → Fin (Fintype.card S) := fun x =>
    if hx : x = v then e ⟨u, G.graph.ne_of_adj hadj⟩ else e ⟨x, hx⟩
  exact
    { order := Fintype.card S
      graph :=
        { Adj := fun a b => a ≠ b ∧ ∃ x y, f x = a ∧ f y = b ∧ G.graph.Adj x y
          symm := ⟨fun a b ⟨hne, x, y, hx, hy, hxy⟩ => ⟨hne.symm, y, x, hy, hx, G.graph.adj_symm hxy⟩⟩
          loopless := ⟨fun a ⟨hne, _⟩ => hne rfl⟩ } }

lemma contractEdge_contractGraph (G : FiniteGraph) (u v : Fin G.order) (hadj : G.graph.Adj u v) :
    ContractEdge G (contractGraph G u v hadj) u v := by
  unfold contractGraph
  dsimp only
  let S := {x : Fin G.order // x ≠ v}
  let e : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
  let f : Fin G.order → Fin (Fintype.card S) := fun x =>
    if hx : x = v then e ⟨u, G.graph.ne_of_adj hadj⟩ else e ⟨x, hx⟩
  refine ⟨hadj, f, ?_, ?_, ?_⟩
  · intro a
    refine ⟨(e.symm a).1, ?_⟩
    simp [f, (e.symm a).2]
  · intro x y
    by_cases hx : x = v <;> by_cases hy : y = v
    · subst x; subst y; simp [f]
    · subst x
      dsimp only [f]
      rw [dif_pos rfl, dif_neg hy, e.injective.eq_iff, Subtype.mk.injEq]
      constructor
      · intro h; right; right; exact ⟨rfl, h.symm⟩
      · rintro (h | ⟨h1, _⟩ | ⟨_, h2⟩)
        · exact (hy h.symm).elim
        · exact (G.graph.ne_of_adj hadj h1.symm).elim
        · exact h2.symm
    · subst y
      dsimp only [f]
      rw [dif_neg hx, dif_pos rfl, e.injective.eq_iff, Subtype.mk.injEq]
      constructor
      · intro h; right; left; exact ⟨h, rfl⟩
      · rintro (h | ⟨h1, _⟩ | ⟨_, h2⟩)
        · exact (hx h).elim
        · exact h1
        · exact (G.graph.ne_of_adj hadj h2.symm).elim
    · dsimp only [f]
      rw [dif_neg hx, dif_neg hy, e.injective.eq_iff, Subtype.mk.injEq]
      constructor
      · intro h; left; exact h
      · rintro (h | ⟨_, h2⟩ | ⟨h1, _⟩)
        · exact h
        · exact (hy h2).elim
        · exact (hx h1).elim
  · intro a b
    rfl

/-! ### SuppressionAt, Suppression, and Diamond Lemma -/

def SuppressionAt (G H : FiniteGraph) (z : Fin G.order) (f : Fin H.order ↪ Fin G.order) : Prop :=
  ∃ x y : Fin G.order, x ≠ y ∧ ¬ G.graph.Adj x y ∧
    (∀ w, G.graph.Adj z w ↔ w = x ∨ w = y) ∧
    Set.range f = {w | w ≠ z} ∧
    ∀ a b, H.graph.Adj a b ↔ a ≠ b ∧
      (G.graph.Adj (f a) (f b) ∨ (G.graph.Adj (f a) z ∧ G.graph.Adj (f b) z))

lemma suppression_iff_exists_at (G H : FiniteGraph) :
    Suppression G H ↔ ∃ z f, SuppressionAt G H z f := by
  constructor
  · rintro ⟨z, x, y, hxy, hna, hz, f, hrange, hadj⟩
    exact ⟨z, f, x, y, hxy, hna, hz, hrange, hadj⟩
  · rintro ⟨z, f, x, y, hxy, hna, hz, hrange, hadj⟩
    exact ⟨z, x, y, hxy, hna, hz, f, hrange, hadj⟩

lemma suppressionAt_order {G H : FiniteGraph} {z : Fin G.order} {f : Fin H.order ↪ Fin G.order}
    (hs : SuppressionAt G H z f) : G.order = H.order + 1 := by
  rcases hs with ⟨_, _, _, _, _, hrange, _⟩
  have hbij : Function.Bijective (fun a : Fin H.order => (⟨f a, by
    have : f a ∈ Set.range f := ⟨a, rfl⟩
    rw [hrange] at this
    exact this⟩ : {w : Fin G.order // w ≠ z})) := by
    constructor
    · intro a b hab
      exact f.injective (congrArg Subtype.val hab)
    · rintro ⟨w, hw⟩
      have : w ∈ Set.range f := by rw [hrange]; exact hw
      rcases this with ⟨a, rfl⟩
      exact ⟨a, rfl⟩
  have hcard : H.order = Fintype.card {w : Fin G.order // w ≠ z} := by
    rw [← Fintype.card_fin H.order]
    exact Fintype.card_of_bijective hbij
  have hcard2 : Fintype.card {w : Fin G.order // w ≠ z} + 1 = G.order := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
    have hpos : 0 < G.order := Fin.pos z
    omega
  omega

lemma suppressionAt_ne_z {G H : FiniteGraph} {z : Fin G.order} {f : Fin H.order ↪ Fin G.order}
    (hs : SuppressionAt G H z f) (a : Fin H.order) : f a ≠ z := by
  rcases hs with ⟨_, _, _, _, _, hrange, _⟩
  have : f a ∈ Set.range f := ⟨a, rfl⟩
  rw [hrange] at this
  exact this

lemma suppressionAt_surj_ne_z {G H : FiniteGraph} {z : Fin G.order} {f : Fin H.order ↪ Fin G.order}
    (hs : SuppressionAt G H z f) {w : Fin G.order} (hw : w ≠ z) : ∃ a, f a = w := by
  rcases hs with ⟨_, _, _, _, _, hrange, _⟩
  have : w ∈ Set.range f := by rw [hrange]; exact hw
  exact this

lemma suppressionAt_unique {G H₁ H₂ : FiniteGraph} {z : Fin G.order}
    {f₁ : Fin H₁.order ↪ Fin G.order} {f₂ : Fin H₂.order ↪ Fin G.order}
    (hs₁ : SuppressionAt G H₁ z f₁) (hs₂ : SuppressionAt G H₂ z f₂) :
    Nonempty (H₁.graph ≃g H₂.graph) := by
  have h1 : ∀ a, ∃ b, f₂ b = f₁ a := fun a =>
    suppressionAt_surj_ne_z hs₂ (suppressionAt_ne_z hs₁ a)
  have h2 : ∀ b, ∃ a, f₁ a = f₂ b := fun b =>
    suppressionAt_surj_ne_z hs₁ (suppressionAt_ne_z hs₂ b)
  let toF : Fin H₁.order → Fin H₂.order := fun a => Classical.choose (h1 a)
  let invF : Fin H₂.order → Fin H₁.order := fun b => Classical.choose (h2 b)
  have hto : ∀ a, f₂ (toF a) = f₁ a := fun a => Classical.choose_spec (h1 a)
  have hinv : ∀ b, f₁ (invF b) = f₂ b := fun b => Classical.choose_spec (h2 b)
  rcases hs₁ with ⟨_, _, _, _, _, _, hadj₁⟩
  rcases hs₂ with ⟨_, _, _, _, _, _, hadj₂⟩
  refine ⟨⟨⟨toF, invF, ?_, ?_⟩, ?_⟩⟩
  · intro a; apply f₁.injective; rw [hinv, hto]
  · intro b; apply f₂.injective; rw [hto, hinv]
  · intro a b
    change H₂.graph.Adj (toF a) (toF b) ↔ H₁.graph.Adj a b
    rw [hadj₂, hadj₁, hto, hto]
    have hne : toF a ≠ toF b ↔ a ≠ b := by
      constructor
      · intro h hab; exact h (congrArg toF hab)
      · intro h hab; exact h (f₁.injective (by rw [← hto, ← hto, hab]))
    rw [hne]

lemma suppressionAt_iso {G G' H H' : FiniteGraph} {z : Fin G.order}
    {f : Fin H.order ↪ Fin G.order} (hs : SuppressionAt G H z f)
    (eG : G.graph ≃g G'.graph) (eH : H.graph ≃g H'.graph) :
    SuppressionAt G' H' (eG z) ((eH.symm.toEmbedding.toEmbedding.trans f).trans eG.toEmbedding.toEmbedding) := by
  rcases hs with ⟨x, y, hxy, hna, hz, hrange, hadj⟩
  have htr : ∀ a, ((eH.symm.toEmbedding.toEmbedding.trans f).trans eG.toEmbedding.toEmbedding) a =
      eG (f (eH.symm a)) := fun _ => rfl
  refine ⟨eG x, eG y, fun h => hxy (eG.injective h), fun h => hna (eG.map_rel_iff.mp h), ?_, ?_, ?_⟩
  · intro w
    have h1 : G'.graph.Adj (eG z) w ↔ G.graph.Adj z (eG.symm w) := by
      simpa using (eG.map_rel_iff (a := z) (b := eG.symm w))
    rw [h1, hz]
    constructor
    · rintro (h | h)
      · left; rw [← h]; simp
      · right; rw [← h]; simp
    · rintro (rfl | rfl)
      · left; simp
      · right; simp
  · ext w
    simp only [Set.mem_range, htr, Set.mem_setOf_eq]
    constructor
    · rintro ⟨a, rfl⟩ h
      have : f (eH.symm a) = z := eG.injective h
      have hne : f (eH.symm a) ≠ z := by
        have hm : f (eH.symm a) ∈ Set.range f := ⟨eH.symm a, rfl⟩
        rw [hrange] at hm; exact hm
      exact hne this
    · intro hw
      have hne : eG.symm w ≠ z := fun h => hw (by rw [← h]; simp)
      have hm : eG.symm w ∈ Set.range f := by rw [hrange]; exact hne
      rcases hm with ⟨a, ha⟩
      exact ⟨eH a, by simp [ha]⟩
  · intro a b
    rw [htr, htr, eG.map_rel_iff, eG.map_rel_iff, eG.map_rel_iff]
    rw [← eH.symm.map_rel_iff, hadj]
    have hne : eH.symm a ≠ eH.symm b ↔ a ≠ b := by
      constructor
      · intro h hab; exact h (by rw [hab])
      · intro h hab; exact h (eH.symm.injective hab)
    rw [hne]

lemma suppressionAt_degree_z {G H : FiniteGraph} {z : Fin G.order}
    {f : Fin H.order ↪ Fin G.order} (hs : SuppressionAt G H z f) :
    degree G z = 2 := by
  rcases hs with ⟨x, y, hxy, _, hz, _, _⟩
  rw [degree_eq_card_neighborFinset]
  have hset : Finset.univ.filter (G.graph.Adj z) = {x, y} := by
    ext w
    simp [hz]
  rw [hset, Finset.card_pair hxy]

lemma suppressionAt_degree_preserved {G H : FiniteGraph} {z : Fin G.order}
    {f : Fin H.order ↪ Fin G.order} (hs : SuppressionAt G H z f) (a : Fin H.order) :
    degree H a = degree G (f a) := by
  rcases hs with ⟨x, y, hxy, hna, hz, hrange, hadj⟩
  have hfa_ne_z : f a ≠ z := by
    have : f a ∈ Set.range f := ⟨a, rfl⟩
    rw [hrange] at this; exact this
  unfold OMA.S_mo_380218.degree
  by_cases hfax : f a = x
  · have hzx : G.graph.Adj z x := (hz x).mpr (Or.inl rfl)
    have hxz : G.graph.Adj x z := G.graph.adj_symm hzx
    have hy_ne_z : y ≠ z := G.graph.ne_of_adj (G.graph.adj_symm ((hz y).mpr (Or.inr rfl)))
    have hby : ∃ b, f b = y := by
      have : y ∈ Set.range f := by rw [hrange]; exact hy_ne_z
      exact this
    rcases hby with ⟨by_, hby_eq⟩
    have ha_ne_by : a ≠ by_ := fun h => hxy (by rw [← hfax, h, hby_eq])
    refine Nat.card_congr ?_
    refine
      { toFun := fun ⟨b, hb⟩ =>
          if hby : b = by_ then ⟨z, by rw [SimpleGraph.mem_neighborSet, hfax]; exact hxz⟩
          else ⟨f b, by
            rw [SimpleGraph.mem_neighborSet, hadj] at hb
            rw [SimpleGraph.mem_neighborSet]
            rcases hb with ⟨hne, h1 | ⟨_, h3⟩⟩
            · exact h1
            · exfalso
              rcases (hz (f b)).mp (G.graph.adj_symm h3) with hbx | hby2
              · exact hne (f.injective (hfax.trans hbx.symm))
              · exact hby (f.injective (hby2.trans hby_eq.symm))⟩
        invFun := fun ⟨w, hw⟩ =>
          if hwz : w = z then ⟨by_, by
            rw [SimpleGraph.mem_neighborSet, hadj]
            refine ⟨ha_ne_by, Or.inr ⟨?_, ?_⟩⟩
            · rw [hfax]; exact hxz
            · rw [hby_eq]; exact G.graph.adj_symm ((hz y).mpr (Or.inr rfl))⟩
          else
            let b := Classical.choose (show w ∈ Set.range f by rw [hrange]; exact hwz)
            have hb : f b = w := Classical.choose_spec (show w ∈ Set.range f by rw [hrange]; exact hwz)
            ⟨b, by
              rw [SimpleGraph.mem_neighborSet] at hw
              rw [SimpleGraph.mem_neighborSet, hadj]
              refine ⟨fun hab => G.graph.ne_of_adj hw (by rw [← hb, ← hab]), Or.inl ?_⟩
              rw [hb]; exact hw⟩
        left_inv := ?_
        right_inv := ?_ }
    · rintro ⟨b, hb⟩
      by_cases h1 : b = by_
      · subst h1; simp
      · simp only [h1, ↓reduceDIte]
        have hfb_ne_z : f b ≠ z := by
          have : f b ∈ Set.range f := ⟨b, rfl⟩
          rw [hrange] at this; exact this
        simp only [hfb_ne_z, ↓reduceDIte]
        ext1
        exact f.injective (Classical.choose_spec (show f b ∈ Set.range f by rw [hrange]; exact hfb_ne_z))
    · rintro ⟨w, hw⟩
      by_cases h1 : w = z
      · subst h1; simp
      · simp only [h1, ↓reduceDIte]
        have hspec : f (Classical.choose (show w ∈ Set.range f by rw [hrange]; exact h1)) = w :=
          Classical.choose_spec (show w ∈ Set.range f by rw [hrange]; exact h1)
        have hne_by : Classical.choose (show w ∈ Set.range f by rw [hrange]; exact h1) ≠ by_ := by
          intro heq
          rw [heq, hby_eq] at hspec
          rw [hfax, ← hspec] at hw
          exact hna hw
        simp only [hne_by, ↓reduceDIte]
        ext1; exact hspec
  · by_cases hfay : f a = y
    · have hzy : G.graph.Adj z y := (hz y).mpr (Or.inr rfl)
      have hyz : G.graph.Adj y z := G.graph.adj_symm hzy
      have hx_ne_z : x ≠ z := G.graph.ne_of_adj (G.graph.adj_symm ((hz x).mpr (Or.inl rfl)))
      have hbx : ∃ b, f b = x := by
        have : x ∈ Set.range f := by rw [hrange]; exact hx_ne_z
        exact this
      rcases hbx with ⟨bx_, hbx_eq⟩
      have ha_ne_bx : a ≠ bx_ := fun h => hxy (by rw [← hbx_eq, ← h, hfay])
      refine Nat.card_congr ?_
      refine
        { toFun := fun ⟨b, hb⟩ =>
            if hbx : b = bx_ then ⟨z, by rw [SimpleGraph.mem_neighborSet, hfay]; exact hyz⟩
            else ⟨f b, by
              rw [SimpleGraph.mem_neighborSet, hadj] at hb
              rw [SimpleGraph.mem_neighborSet]
              rcases hb with ⟨hne, h1 | ⟨_, h3⟩⟩
              · exact h1
              · exfalso
                rcases (hz (f b)).mp (G.graph.adj_symm h3) with hbx2 | hby2
                · exact hbx (f.injective (hbx2.trans hbx_eq.symm))
                · exact hne (f.injective (hfay.trans hby2.symm))⟩
          invFun := fun ⟨w, hw⟩ =>
            if hwz : w = z then ⟨bx_, by
              rw [SimpleGraph.mem_neighborSet, hadj]
              refine ⟨ha_ne_bx, Or.inr ⟨?_, ?_⟩⟩
              · rw [hfay]; exact hyz
              · rw [hbx_eq]; exact G.graph.adj_symm ((hz x).mpr (Or.inl rfl))⟩
            else
              let b := Classical.choose (show w ∈ Set.range f by rw [hrange]; exact hwz)
              have hb : f b = w := Classical.choose_spec (show w ∈ Set.range f by rw [hrange]; exact hwz)
              ⟨b, by
                rw [SimpleGraph.mem_neighborSet] at hw
                rw [SimpleGraph.mem_neighborSet, hadj]
                refine ⟨fun hab => G.graph.ne_of_adj hw (by rw [← hb, ← hab]), Or.inl ?_⟩
                rw [hb]; exact hw⟩
          left_inv := ?_
          right_inv := ?_ }
      · rintro ⟨b, hb⟩
        by_cases h1 : b = bx_
        · subst h1; simp
        · simp only [h1, ↓reduceDIte]
          have hfb_ne_z : f b ≠ z := by
            have : f b ∈ Set.range f := ⟨b, rfl⟩
            rw [hrange] at this; exact this
          simp only [hfb_ne_z, ↓reduceDIte]
          ext1
          exact f.injective (Classical.choose_spec (show f b ∈ Set.range f by rw [hrange]; exact hfb_ne_z))
      · rintro ⟨w, hw⟩
        by_cases h1 : w = z
        · subst h1; simp
        · simp only [h1, ↓reduceDIte]
          have hspec : f (Classical.choose (show w ∈ Set.range f by rw [hrange]; exact h1)) = w :=
            Classical.choose_spec (show w ∈ Set.range f by rw [hrange]; exact h1)
          have hne_bx : Classical.choose (show w ∈ Set.range f by rw [hrange]; exact h1) ≠ bx_ := by
            intro heq
            rw [heq, hbx_eq] at hspec
            rw [hfay, ← hspec] at hw
            exact hna (G.graph.adj_symm hw)
          simp only [hne_bx, ↓reduceDIte]
          ext1; exact hspec
    · have hna_z : ¬ G.graph.Adj (f a) z := fun h => by
        rcases (hz (f a)).mp (G.graph.adj_symm h) with h1 | h2
        · exact hfax h1
        · exact hfay h2
      refine Nat.card_congr ?_
      refine
        { toFun := fun ⟨b, hb⟩ => ⟨f b, by
            rw [SimpleGraph.mem_neighborSet, hadj] at hb
            rw [SimpleGraph.mem_neighborSet]
            rcases hb with ⟨_, h1 | ⟨h2, _⟩⟩
            · exact h1
            · exact (hna_z h2).elim⟩
          invFun := fun ⟨w, hw⟩ =>
            have hwz : w ≠ z := fun h => hna_z (by rwa [← h])
            let b := Classical.choose (show w ∈ Set.range f by rw [hrange]; exact hwz)
            have hb : f b = w := Classical.choose_spec (show w ∈ Set.range f by rw [hrange]; exact hwz)
            ⟨b, by
              rw [SimpleGraph.mem_neighborSet] at hw
              rw [SimpleGraph.mem_neighborSet, hadj]
              refine ⟨fun hab => G.graph.ne_of_adj hw (by rw [← hb, ← hab]), Or.inl ?_⟩
              rw [hb]; exact hw⟩
          left_inv := ?_
          right_inv := ?_ }
      · rintro ⟨b, hb⟩
        ext1
        have hfb_ne_z : f b ≠ z := by
          have : f b ∈ Set.range f := ⟨b, rfl⟩
          rw [hrange] at this; exact this
        exact f.injective (Classical.choose_spec (show f b ∈ Set.range f by rw [hrange]; exact hfb_ne_z))
      · rintro ⟨w, hw⟩
        ext1
        have hwz : w ≠ z := fun h => hna_z (by rwa [← h])
        exact Classical.choose_spec (show w ∈ Set.range f by rw [hrange]; exact hwz)

lemma suppression_to_contraction {G H : FiniteGraph} (hs : Suppression G H) :
    Contraction G H := by
  rcases hs with ⟨z, x, y, hxy, hna, hz, f, hrange, hadj⟩
  have hzx : G.graph.Adj z x := (hz x).mpr (Or.inl rfl)
  have hx_ne_z : x ≠ z := (G.graph.ne_of_adj hzx).symm
  have hbx : x ∈ Set.range f := by rw [hrange]; exact hx_ne_z
  let ax := Classical.choose hbx
  have hax : f ax = x := Classical.choose_spec hbx
  let g : Fin G.order → Fin H.order := fun w =>
    if hw : w = z then ax
    else Classical.choose (show w ∈ Set.range f by rw [hrange]; exact hw)
  have hg_f : ∀ a, g (f a) = a := fun a => by
    have hne : f a ≠ z := by
      have : f a ∈ Set.range f := ⟨a, rfl⟩
      rw [hrange] at this; exact this
    simp only [g, hne, ↓reduceDIte]
    exact f.injective (Classical.choose_spec (show f a ∈ Set.range f by rw [hrange]; exact hne))
  have hf_g : ∀ w, w ≠ z → f (g w) = w := fun w hw => by
    simp only [g, hw, ↓reduceDIte]
    exact Classical.choose_spec (show w ∈ Set.range f by rw [hrange]; exact hw)
  refine ⟨z, x, hzx, g, ?_, ?_, ?_⟩
  · intro a; exact ⟨f a, hg_f a⟩
  · intro p q
    by_cases hp : p = z <;> by_cases hq : q = z
    · subst p; subst q; simp [g]
    · subst p
      dsimp only [g]
      rw [dif_pos rfl, dif_neg hq]
      constructor
      · intro h
        right; left
        refine ⟨rfl, ?_⟩
        have := congrArg f h
        rw [hax, Classical.choose_spec (show q ∈ Set.range f by rw [hrange]; exact hq)] at this
        exact this.symm
      · rintro (h | ⟨_, hqx⟩ | ⟨h1, _⟩)
        · exact (hq h.symm).elim
        · subst q
          exact f.injective (hax.trans (Classical.choose_spec (show x ∈ Set.range f by rw [hrange]; exact hq)).symm)
        · exact (hx_ne_z h1.symm).elim
    · subst q
      dsimp only [g]
      rw [dif_neg hp, dif_pos rfl]
      constructor
      · intro h
        right; right
        refine ⟨?_, rfl⟩
        have := congrArg f h
        rw [hax, Classical.choose_spec (show p ∈ Set.range f by rw [hrange]; exact hp)] at this
        exact this
      · rintro (h | ⟨h1, _⟩ | ⟨hpx, _⟩)
        · exact (hp h).elim
        · exact (hp h1).elim
        · subst p
          exact f.injective ((Classical.choose_spec (show x ∈ Set.range f by rw [hrange]; exact hp)).trans hax.symm)
    · constructor
      · intro h
        left
        have := congrArg f h
        rwa [hf_g p hp, hf_g q hq] at this
      · rintro (rfl | ⟨h1, _⟩ | ⟨_, h2⟩)
        · rfl
        · exact (hp h1).elim
        · exact (hq h2).elim
  · intro a b
    rw [hadj]
    constructor
    · rintro ⟨hne, h1 | ⟨h2, h3⟩⟩
      · exact ⟨hne, f a, f b, hg_f a, hg_f b, h1⟩
      · rcases (hz (f a)).mp (G.graph.adj_symm h2) with ha | ha
        · have ha_eq : a = ax := f.injective (ha.trans hax.symm)
          refine ⟨hne, z, f b, ?_, hg_f b, G.graph.adj_symm h3⟩
          simp [g, ha_eq]
        · rcases (hz (f b)).mp (G.graph.adj_symm h3) with hb | hb
          · have hb_eq : b = ax := f.injective (hb.trans hax.symm)
            refine ⟨hne, f a, z, hg_f a, ?_, h2⟩
            simp [g, hb_eq]
          · exact (hne (f.injective (ha.trans hb.symm))).elim
    · rintro ⟨hne, p, q, hp, hq, hpq⟩
      refine ⟨hne, ?_⟩
      by_cases hpz : p = z
      · subst p
        have hqz : q ≠ z := (G.graph.ne_of_adj hpq).symm
        have ha : a = ax := by simpa [g] using hp.symm
        have hfb : f b = q := by rw [← hq, hf_g q hqz]
        right
        refine ⟨?_, ?_⟩
        · rw [ha, hax]; exact G.graph.adj_symm hzx
        · rw [hfb]; exact G.graph.adj_symm hpq
      · by_cases hqz : q = z
        · subst q
          have hb : b = ax := by simpa [g] using hq.symm
          have hfa : f a = p := by rw [← hp, hf_g p hpz]
          right
          refine ⟨?_, ?_⟩
          · rw [hfa]; exact hpq
          · rw [hb, hax]; exact G.graph.adj_symm hzx
        · left
          rw [← hp, hf_g p hpz, ← hq, hf_g q hqz]
          exact hpq

lemma isSubdivision_to_isInducedMinor {H S : FiniteGraph} (h : IsSubdivision H S) :
    IsInducedMinor H S := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    rcases hstep with hs | he
    · exact Relation.ReflTransGen.tail ih (Or.inl (suppression_to_contraction hs))
    · obtain ⟨e⟩ := he
      exact Relation.ReflTransGen.tail ih (Or.inr ⟨e.symm.toEmbedding⟩)

lemma isInducedTopologicalMinor_of_suppression {H G' G'' : FiniteGraph}
    (hs : Suppression G' G'') (hm : IsInducedTopologicalMinor H G''.graph) :
    IsInducedTopologicalMinor H G'.graph := by
  rcases hs with ⟨z, x, y, hxy, hna, hz, f, hrange, hadj⟩
  rcases hm with ⟨T, hsub, ⟨emb⟩⟩
  have hx_ne_z : x ≠ z := G'.graph.ne_of_adj (G'.graph.adj_symm ((hz x).mpr (Or.inl rfl)))
  have hy_ne_z : y ≠ z := G'.graph.ne_of_adj (G'.graph.adj_symm ((hz y).mpr (Or.inr rfl)))
  have hax : x ∈ Set.range f := by rw [hrange]; exact hx_ne_z
  have hay : y ∈ Set.range f := by rw [hrange]; exact hy_ne_z
  rcases hax with ⟨ax, hax_eq⟩
  rcases hay with ⟨ay, hay_eq⟩
  by_cases hboth : ax ∈ Set.range emb ∧ ay ∈ Set.range emb
  · rcases hboth with ⟨⟨tx, htx⟩, ⟨ty, hty⟩⟩
    let emb' : Fin (T.order + 1) → Fin G'.order := fun i =>
      if hi : i.1 < T.order then f (emb ⟨i.1, hi⟩) else z
    have hemb'_inj : Function.Injective emb' := by
      intro i j hij
      by_cases hi : i.1 < T.order <;> by_cases hj : j.1 < T.order
      · simp only [emb', hi, hj, ↓reduceDIte] at hij
        have h1 := emb.injective (f.injective hij)
        exact Fin.ext (congrArg (Fin.val : Fin T.order → ℕ) h1)
      · simp only [emb', hi, hj, ↓reduceDIte] at hij
        have : f (emb ⟨i.1, hi⟩) ∈ Set.range f := ⟨emb ⟨i.1, hi⟩, rfl⟩
        rw [hrange] at this
        exact (this hij).elim
      · simp only [emb', hi, hj, ↓reduceDIte] at hij
        have : f (emb ⟨j.1, hj⟩) ∈ Set.range f := ⟨emb ⟨j.1, hj⟩, rfl⟩
        rw [hrange] at this
        exact (this hij.symm).elim
      · have hi' : i.1 = T.order := by omega
        have hj' : j.1 = T.order := by omega
        exact Fin.ext (hi'.trans hj'.symm)
    let T' : FiniteGraph :=
      { order := T.order + 1
        graph :=
          { Adj := fun i j => G'.graph.Adj (emb' i) (emb' j)
            symm := ⟨fun _ _ h => G'.graph.adj_symm h⟩
            loopless := ⟨fun _ h => G'.graph.loopless.irrefl _ h⟩ } }
    have hEmbT' : T'.graph ↪g G'.graph :=
      { toFun := emb'
        inj' := hemb'_inj
        map_rel_iff' := Iff.rfl }
    have hsup : Suppression T' T := by
      refine ⟨Fin.last T.order, Fin.castSucc tx, Fin.castSucc ty, ?_, ?_, ?_,
        Fin.castSuccEmb, ?_, ?_⟩
      · intro h
        have h1 : tx = ty := Fin.castSucc_injective _ h
        apply hxy
        rw [← hax_eq, ← hay_eq, ← htx, ← hty, h1]
      · show ¬ G'.graph.Adj (emb' (Fin.castSucc tx)) (emb' (Fin.castSucc ty))
        simp only [emb', Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.eta, htx, hty, hax_eq, hay_eq]
        exact hna
      · intro w
        show G'.graph.Adj (emb' (Fin.last T.order)) (emb' w) ↔
          w = Fin.castSucc tx ∨ w = Fin.castSucc ty
        have hlast : emb' (Fin.last T.order) = z := by simp [emb']
        rw [hlast, hz]
        by_cases hw : w.1 < T.order
        · simp only [emb', hw, ↓reduceDIte]
          constructor
          · rintro (h | h)
            · left
              have h1 : emb ⟨w.1, hw⟩ = emb tx := f.injective (h.trans (by rw [htx, hax_eq]))
              exact Fin.ext (congrArg (Fin.val : Fin T.order → ℕ) (emb.injective h1))
            · right
              have h1 : emb ⟨w.1, hw⟩ = emb ty := f.injective (h.trans (by rw [hty, hay_eq]))
              exact Fin.ext (congrArg (Fin.val : Fin T.order → ℕ) (emb.injective h1))
          · rintro (rfl | rfl)
            · left; simp [htx, hax_eq]
            · right; simp [hty, hay_eq]
        · have hw' : w = Fin.last T.order := Fin.ext (by
            have : w.1 < T.order + 1 := w.2; simp only [Fin.val_last]; omega)
          subst hw'
          simp only [hlast, hx_ne_z.symm, hy_ne_z.symm, or_self, false_iff]
          rintro (h | h)
          · exact Fin.castSucc_ne_last tx h.symm
          · exact Fin.castSucc_ne_last ty h.symm
      · ext w
        simp only [Set.mem_range, Fin.castSuccEmb_apply, Set.mem_setOf_eq]
        constructor
        · rintro ⟨a, rfl⟩; exact Fin.castSucc_ne_last a
        · intro hw
          have hlt : w.1 < T.order := by
            have h1 : w.1 < T.order + 1 := w.2
            have h2 : w.1 ≠ T.order := fun h => hw (Fin.ext h)
            omega
          exact ⟨⟨w.1, hlt⟩, Fin.ext rfl⟩
      · intro a b
        have h1 : T.graph.Adj a b ↔ G''.graph.Adj (emb a) (emb b) := emb.map_rel_iff.symm
        rw [h1, hadj]
        have hne : emb a ≠ emb b ↔ a ≠ b := by
          constructor
          · intro h hab; exact h (by rw [hab])
          · intro h hab; exact h (emb.injective hab)
        rw [hne]
        show a ≠ b ∧ (G'.graph.Adj (f (emb a)) (f (emb b)) ∨
          G'.graph.Adj (f (emb a)) z ∧ G'.graph.Adj (f (emb b)) z) ↔
          a ≠ b ∧ (G'.graph.Adj (emb' (Fin.castSucc a)) (emb' (Fin.castSucc b)) ∨
          G'.graph.Adj (emb' (Fin.castSucc a)) (emb' (Fin.last T.order)) ∧
          G'.graph.Adj (emb' (Fin.castSucc b)) (emb' (Fin.last T.order)))
        simp [emb']
    exact ⟨T', Relation.ReflTransGen.head (Or.inl hsup) hsub, ⟨hEmbT'⟩⟩
  · refine ⟨T, hsub, ⟨?_⟩⟩
    refine
      { toFun := fun t => f (emb t)
        inj' := fun a b h => emb.injective (f.injective h)
        map_rel_iff' := ?_ }
    intro a b
    change G'.graph.Adj (f (emb a)) (f (emb b)) ↔ T.graph.Adj a b
    rw [← emb.map_rel_iff, hadj]
    constructor
    · intro h
      refine ⟨fun hab => G'.graph.ne_of_adj h (by rw [hab]), Or.inl h⟩
    · rintro ⟨hne, h1 | ⟨h2, h3⟩⟩
      · exact h1
      · exfalso
        rcases (hz (f (emb a))).mp (G'.graph.adj_symm h2) with ha | ha <;>
        rcases (hz (f (emb b))).mp (G'.graph.adj_symm h3) with hb | hb
        · exact hne (f.injective (ha.trans hb.symm))
        · exact hboth ⟨⟨a, f.injective (ha.trans hax_eq.symm)⟩,
            ⟨b, f.injective (hb.trans hay_eq.symm)⟩⟩
        · exact hboth ⟨⟨b, f.injective (hb.trans hax_eq.symm)⟩,
            ⟨a, f.injective (ha.trans hay_eq.symm)⟩⟩
        · exact hne (f.injective (ha.trans hb.symm))

set_option maxHeartbeats 1600000 in
lemma suppression_diamond {G₁ G₂ G₃ : FiniteGraph} {z₁ : Fin G₁.order} {z₂ : Fin G₂.order}
    {f₁ : Fin G₂.order ↪ Fin G₁.order} {f₂ : Fin G₃.order ↪ Fin G₂.order}
    (hs₁ : SuppressionAt G₁ G₂ z₁ f₁) (hs₂ : SuppressionAt G₂ G₃ z₂ f₂) :
    ∃ (G₂' : FiniteGraph) (f₁' : Fin G₂'.order ↪ Fin G₁.order),
      SuppressionAt G₁ G₂' (f₁ z₂) f₁' ∧ Suppression G₂' G₃ := by
  have hord1 : G₁.order = G₂.order + 1 := suppressionAt_order hs₁
  rcases hs₁ with ⟨x₁, y₁, hx₁y₁, hna₁, hz₁, hrange₁, hadj₁⟩
  rcases hs₂ with ⟨x₂, y₂, hx₂y₂, hna₂, hz₂, hrange₂, hadj₂⟩
  have hfz₂_ne_z₁ : f₁ z₂ ≠ z₁ := by
    have : f₁ z₂ ∈ Set.range f₁ := ⟨z₂, rfl⟩
    rw [hrange₁] at this; exact this
  have hfx₂_ne_z₁ : f₁ x₂ ≠ z₁ := by
    have : f₁ x₂ ∈ Set.range f₁ := ⟨x₂, rfl⟩
    rw [hrange₁] at this; exact this
  have hfy₂_ne_z₁ : f₁ y₂ ≠ z₁ := by
    have : f₁ y₂ ∈ Set.range f₁ := ⟨y₂, rfl⟩
    rw [hrange₁] at this; exact this
  have hna₁_x₂y₂ : ¬ G₁.graph.Adj (f₁ x₂) (f₁ y₂) := fun h =>
    hna₂ ((hadj₁ x₂ y₂).mpr ⟨hx₂y₂, Or.inl h⟩)
  -- Determine the two neighbors of f₁ z₂ in G₁
  have hnbr_z₂ : ∃ p q : Fin G₁.order, p ≠ q ∧ ¬ G₁.graph.Adj p q ∧
      (∀ w, G₁.graph.Adj (f₁ z₂) w ↔ w = p ∨ w = q) ∧
      ((p = f₁ x₂ ∧ q = f₁ y₂ ∧ ¬ G₁.graph.Adj (f₁ z₂) z₁) ∨
       (p = z₁ ∧ q = f₁ y₂ ∧ G₁.graph.Adj (f₁ z₂) z₁ ∧ G₁.graph.Adj (f₁ x₂) z₁) ∨
       (p = z₁ ∧ q = f₁ x₂ ∧ G₁.graph.Adj (f₁ z₂) z₁ ∧ G₁.graph.Adj (f₁ y₂) z₁)) := by
    by_cases hadj_z₂_z₁ : G₁.graph.Adj (f₁ z₂) z₁
    · -- f₁ z₂ is x₁ or y₁, and the other of x₁, y₁ must be f₁ x₂ or f₁ y₂
      have hzx₂ : G₂.graph.Adj z₂ x₂ := (hz₂ x₂).mpr (Or.inl rfl)
      have hzy₂ : G₂.graph.Adj z₂ y₂ := (hz₂ y₂).mpr (Or.inr rfl)
      have hnotboth : ¬ (G₁.graph.Adj (f₁ x₂) z₁ ∧ G₁.graph.Adj (f₁ y₂) z₁) := fun ⟨h1, h2⟩ =>
        hna₂ ((hadj₁ x₂ y₂).mpr ⟨hx₂y₂, Or.inr ⟨h1, h2⟩⟩)
      -- Since G₁.Adj (f₁ z₂) z₁, the other neighbor of z₁ is adjacent to z₂ in G₂
      have hother : ∃ u : Fin G₂.order, u ≠ z₂ ∧ G₁.graph.Adj (f₁ u) z₁ := by
        rcases (hz₁ (f₁ z₂)).mp (G₁.graph.adj_symm hadj_z₂_z₁) with h | h
        · have hy₁_ne_z₁ : y₁ ≠ z₁ := G₁.graph.ne_of_adj (G₁.graph.adj_symm ((hz₁ y₁).mpr (Or.inr rfl)))
          have : y₁ ∈ Set.range f₁ := by rw [hrange₁]; exact hy₁_ne_z₁
          rcases this with ⟨u, hu⟩
          refine ⟨u, fun heq => hx₁y₁ (by rw [← h, ← heq, hu]), ?_⟩
          rw [hu]; exact G₁.graph.adj_symm ((hz₁ y₁).mpr (Or.inr rfl))
        · have hx₁_ne_z₁ : x₁ ≠ z₁ := G₁.graph.ne_of_adj (G₁.graph.adj_symm ((hz₁ x₁).mpr (Or.inl rfl)))
          have : x₁ ∈ Set.range f₁ := by rw [hrange₁]; exact hx₁_ne_z₁
          rcases this with ⟨u, hu⟩
          refine ⟨u, fun heq => hx₁y₁ (by rw [← hu, heq, h]), ?_⟩
          rw [hu]; exact G₁.graph.adj_symm ((hz₁ x₁).mpr (Or.inl rfl))
      rcases hother with ⟨u, huz, huz₁⟩
      have hu_adj : G₂.graph.Adj z₂ u := (hadj₁ z₂ u).mpr ⟨huz.symm, Or.inr ⟨hadj_z₂_z₁, huz₁⟩⟩
      rcases (hz₂ u).mp hu_adj with rfl | rfl
      · -- u = x₂, so G₁.Adj (f₁ x₂) z₁ and ¬ G₁.Adj (f₁ y₂) z₁
        have hny₂ : ¬ G₁.graph.Adj (f₁ y₂) z₁ := fun h => hnotboth ⟨huz₁, h⟩
        have hgy₂ : G₁.graph.Adj (f₁ z₂) (f₁ y₂) := by
          rcases ((hadj₁ z₂ y₂).mp hzy₂).2 with h | ⟨_, h⟩
          · exact h
          · exact (hny₂ h).elim
        refine ⟨z₁, f₁ y₂, hfy₂_ne_z₁.symm, fun h => hny₂ (G₁.graph.adj_symm h), ?_,
          Or.inr (Or.inl ⟨rfl, rfl, hadj_z₂_z₁, huz₁⟩)⟩
        intro w
        constructor
        · intro hw
          by_cases hwz : w = z₁
          · left; exact hwz
          · right
            have : w ∈ Set.range f₁ := by rw [hrange₁]; exact hwz
            rcases this with ⟨b, rfl⟩
            have hzb : G₂.graph.Adj z₂ b :=
              (hadj₁ z₂ b).mpr ⟨fun h => G₁.graph.ne_of_adj hw (by rw [h]), Or.inl hw⟩
            rcases (hz₂ b).mp hzb with hbx | hby
            · exfalso
              rw [hbx] at hw
              rcases (hz₁ (f₁ z₂)).mp (G₁.graph.adj_symm hadj_z₂_z₁) with h1 | h1 <;>
              rcases (hz₁ (f₁ u)).mp (G₁.graph.adj_symm huz₁) with h2 | h2
              · exact huz (f₁.injective (h2.trans h1.symm))
              · rw [h1, h2] at hw; exact hna₁ hw
              · rw [h1, h2] at hw; exact hna₁ (G₁.graph.adj_symm hw)
              · exact huz (f₁.injective (h2.trans h1.symm))
            · rw [hby]
        · rintro (rfl | rfl)
          · exact hadj_z₂_z₁
          · exact hgy₂
      · -- u = y₂, symmetric
        have hnx₂ : ¬ G₁.graph.Adj (f₁ x₂) z₁ := fun h => hnotboth ⟨h, huz₁⟩
        have hgx₂ : G₁.graph.Adj (f₁ z₂) (f₁ x₂) := by
          rcases ((hadj₁ z₂ x₂).mp hzx₂).2 with h | ⟨_, h⟩
          · exact h
          · exact (hnx₂ h).elim
        refine ⟨z₁, f₁ x₂, hfx₂_ne_z₁.symm, fun h => hnx₂ (G₁.graph.adj_symm h), ?_,
          Or.inr (Or.inr ⟨rfl, rfl, hadj_z₂_z₁, huz₁⟩)⟩
        intro w
        constructor
        · intro hw
          by_cases hwz : w = z₁
          · left; exact hwz
          · right
            have : w ∈ Set.range f₁ := by rw [hrange₁]; exact hwz
            rcases this with ⟨b, rfl⟩
            have hzb : G₂.graph.Adj z₂ b :=
              (hadj₁ z₂ b).mpr ⟨fun h => G₁.graph.ne_of_adj hw (by rw [h]), Or.inl hw⟩
            rcases (hz₂ b).mp hzb with hbx | hby
            · rw [hbx]
            · exfalso
              rw [hby] at hw
              rcases (hz₁ (f₁ z₂)).mp (G₁.graph.adj_symm hadj_z₂_z₁) with h1 | h1 <;>
              rcases (hz₁ (f₁ u)).mp (G₁.graph.adj_symm huz₁) with h2 | h2
              · exact huz (f₁.injective (h2.trans h1.symm))
              · rw [h1, h2] at hw; exact hna₁ hw
              · rw [h1, h2] at hw; exact hna₁ (G₁.graph.adj_symm hw)
              · exact huz (f₁.injective (h2.trans h1.symm))
        · rintro (rfl | rfl)
          · exact hadj_z₂_z₁
          · exact hgx₂
    · -- ¬ G₁.Adj (f₁ z₂) z₁: neighbors of f₁ z₂ in G₁ are f₁ x₂ and f₁ y₂
      have hzx₂ : G₁.graph.Adj (f₁ z₂) (f₁ x₂) := by
        rcases ((hadj₁ z₂ x₂).mp ((hz₂ x₂).mpr (Or.inl rfl))).2 with h | ⟨h, _⟩
        · exact h
        · exact (hadj_z₂_z₁ h).elim
      have hzy₂ : G₁.graph.Adj (f₁ z₂) (f₁ y₂) := by
        rcases ((hadj₁ z₂ y₂).mp ((hz₂ y₂).mpr (Or.inr rfl))).2 with h | ⟨h, _⟩
        · exact h
        · exact (hadj_z₂_z₁ h).elim
      refine ⟨f₁ x₂, f₁ y₂, fun h => hx₂y₂ (f₁.injective h), hna₁_x₂y₂, ?_,
        Or.inl ⟨rfl, rfl, hadj_z₂_z₁⟩⟩
      intro w
      constructor
      · intro hw
        have hwz : w ≠ z₁ := fun h => hadj_z₂_z₁ (by rwa [← h])
        have : w ∈ Set.range f₁ := by rw [hrange₁]; exact hwz
        rcases this with ⟨b, rfl⟩
        have hzb : G₂.graph.Adj z₂ b :=
          (hadj₁ z₂ b).mpr ⟨fun h => G₁.graph.ne_of_adj hw (by rw [h]), Or.inl hw⟩
        rcases (hz₂ b).mp hzb with rfl | rfl
        · left; rfl
        · right; rfl
      · rintro (rfl | rfl)
        · exact hzx₂
        · exact hzy₂
  rcases hnbr_z₂ with ⟨p, q, hpq, hna_pq, hfz₂_nbr, hcase⟩
  -- Build G₂' by suppressing f₁ z₂ in G₁
  have hcard_eq : Fintype.card (Fin G₂.order) = Fintype.card {w : Fin G₁.order // w ≠ f₁ z₂} := by
    rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
    omega
  let eqv : Fin G₂.order ≃ {w : Fin G₁.order // w ≠ f₁ z₂} := Fintype.equivOfCardEq hcard_eq
  let f₁' : Fin G₂.order ↪ Fin G₁.order :=
    { toFun := fun a => (eqv a).1
      inj' := fun a b h => eqv.injective (Subtype.ext h) }
  have hf₁'_apply : ∀ a, f₁' a = (eqv a).1 := fun _ => rfl
  have hrange₁' : Set.range f₁' = {w | w ≠ f₁ z₂} := by
    ext w
    simp only [Set.mem_range, Set.mem_setOf_eq, hf₁'_apply]
    constructor
    · rintro ⟨a, rfl⟩; exact (eqv a).2
    · intro hw; exact ⟨eqv.symm ⟨w, hw⟩, by simp⟩
  let G₂' : FiniteGraph :=
    { order := G₂.order
      graph :=
        { Adj := fun a b => a ≠ b ∧
            (G₁.graph.Adj (f₁' a) (f₁' b) ∨
              (G₁.graph.Adj (f₁' a) (f₁ z₂) ∧ G₁.graph.Adj (f₁' b) (f₁ z₂)))
          symm := ⟨fun a b ⟨hne, h⟩ => ⟨hne.symm, by
            rcases h with h1 | ⟨h2, h3⟩
            · exact Or.inl (G₁.graph.adj_symm h1)
            · exact Or.inr ⟨h3, h2⟩⟩⟩
          loopless := ⟨fun a ⟨hne, _⟩ => hne rfl⟩ } }
  have hs₁' : SuppressionAt G₁ G₂' (f₁ z₂) f₁' :=
    ⟨p, q, hpq, hna_pq, hfz₂_nbr, hrange₁', fun _ _ => Iff.rfl⟩
  -- Now prove Suppression G₂' G₃ by suppressing z₁' = eqv.symm ⟨z₁, hfz₂_ne_z₁.symm⟩
  let z₁' : Fin G₂'.order := eqv.symm ⟨z₁, hfz₂_ne_z₁.symm⟩
  have hf₁'_z₁' : f₁' z₁' = z₁ := by rw [hf₁'_apply]; simp [z₁']
  let f₂' : Fin G₃.order ↪ Fin G₂'.order :=
    { toFun := fun c => eqv.symm ⟨f₁ (f₂ c), fun h => by
        have hne : f₂ c ≠ z₂ := by
          have : f₂ c ∈ Set.range f₂ := ⟨c, rfl⟩
          rw [hrange₂] at this; exact this
        exact hne (f₁.injective h)⟩
      inj' := fun a b h => by
        have h1 := congrArg (fun x => (eqv x).1) h
        simp only [Equiv.apply_symm_apply] at h1
        exact f₂.injective (f₁.injective h1) }
  have hf₁'_f₂' : ∀ c, f₁' (f₂' c) = f₁ (f₂ c) := fun c => by
    rw [hf₁'_apply]
    change (eqv (eqv.symm ⟨f₁ (f₂ c), _⟩)).1 = f₁ (f₂ c)
    simp
  have hrange₂' : Set.range f₂' = {w | w ≠ z₁'} := by
    ext w
    simp only [Set.mem_range, Set.mem_setOf_eq]
    constructor
    · rintro ⟨c, rfl⟩ h
      have h1 := congrArg f₁' h
      rw [hf₁'_f₂', hf₁'_z₁'] at h1
      have : f₁ (f₂ c) ∈ Set.range f₁ := ⟨f₂ c, rfl⟩
      rw [hrange₁] at this
      exact this h1
    · intro hw
      have hne_z₁ : f₁' w ≠ z₁ := fun h => hw (f₁'.injective (h.trans hf₁'_z₁'.symm))
      have hmem1 : f₁' w ∈ Set.range f₁ := by rw [hrange₁]; exact hne_z₁
      rcases hmem1 with ⟨b, hb⟩
      have hb_ne_z₂ : b ≠ z₂ := fun h => (eqv w).2 (by rw [← hf₁'_apply, ← hb, h])
      have hmem2 : b ∈ Set.range f₂ := by rw [hrange₂]; exact hb_ne_z₂
      rcases hmem2 with ⟨c, hc⟩
      refine ⟨c, f₁'.injective ?_⟩
      rw [hf₁'_f₂', hc, hb]
  -- Helper: check G₃.Adj a b ↔ G₂'-suppression-at-z₁'
  refine ⟨G₂', f₁', hs₁', ?_⟩
  rcases hcase with ⟨rfl, rfl, hna_z₂_z₁⟩ | ⟨hp_eq, rfl, hadj_z₂_z₁, hadj_x₂_z₁⟩ | ⟨hp_eq, rfl, hadj_z₂_z₁, hadj_y₂_z₁⟩
  · -- Case A: ¬ G₁.Adj (f₁ z₂) z₁, p = f₁ x₂, q = f₁ y₂
    have hx₁_ne : x₁ ≠ f₁ z₂ := fun h => hna_z₂_z₁ (by rw [← h]; exact G₁.graph.adj_symm ((hz₁ x₁).mpr (Or.inl rfl)))
    have hy₁_ne : y₁ ≠ f₁ z₂ := fun h => hna_z₂_z₁ (by rw [← h]; exact G₁.graph.adj_symm ((hz₁ y₁).mpr (Or.inr rfl)))
    let x₁' : Fin G₂'.order := eqv.symm ⟨x₁, hx₁_ne⟩
    let y₁' : Fin G₂'.order := eqv.symm ⟨y₁, hy₁_ne⟩
    have hfx₁' : f₁' x₁' = x₁ := by rw [hf₁'_apply]; simp [x₁']
    have hfy₁' : f₁' y₁' = y₁ := by rw [hf₁'_apply]; simp [y₁']
    refine ⟨z₁', x₁', y₁', fun h => hx₁y₁ (by rw [← hfx₁', ← hfy₁', h]), ?_, ?_, f₂', hrange₂', ?_⟩
    · rintro ⟨_, h1 | ⟨h2, h3⟩⟩
      · rw [hfx₁', hfy₁'] at h1; exact hna₁ h1
      · rw [hfx₁'] at h2; rw [hfy₁'] at h3
        -- {x₁, y₁} = {f₁ x₂, f₁ y₂}, which means x₂ and y₂ are adjacent in G₂!
        have hbx₁ : G₁.graph.Adj x₁ z₁ := G₁.graph.adj_symm ((hz₁ x₁).mpr (Or.inl rfl))
        have hby₁ : G₁.graph.Adj y₁ z₁ := G₁.graph.adj_symm ((hz₁ y₁).mpr (Or.inr rfl))
        rcases (hfz₂_nbr x₁).mp (G₁.graph.adj_symm h2) with hx | hx <;>
        rcases (hfz₂_nbr y₁).mp (G₁.graph.adj_symm h3) with hy | hy
        · exact hx₁y₁ (hx.trans hy.symm)
        · exact hna₂ ((hadj₁ x₂ y₂).mpr ⟨hx₂y₂, Or.inr ⟨by rwa [← hx], by rwa [← hy]⟩⟩)
        · exact hna₂ ((hadj₁ x₂ y₂).mpr ⟨hx₂y₂, Or.inr ⟨by rwa [← hy], by rwa [← hx]⟩⟩)
        · exact hx₁y₁ (hx.trans hy.symm)
    · intro w
      show (z₁' ≠ w ∧ (G₁.graph.Adj (f₁' z₁') (f₁' w) ∨
        G₁.graph.Adj (f₁' z₁') (f₁ z₂) ∧ G₁.graph.Adj (f₁' w) (f₁ z₂))) ↔ w = x₁' ∨ w = y₁'
      rw [hf₁'_z₁']
      have hno : ¬ G₁.graph.Adj z₁ (f₁ z₂) := fun h => hna_z₂_z₁ (G₁.graph.adj_symm h)
      simp only [hno, false_and, or_false, hz₁]
      constructor
      · rintro ⟨_, h | h⟩
        · left; exact f₁'.injective (h.trans hfx₁'.symm)
        · right; exact f₁'.injective (h.trans hfy₁'.symm)
      · rintro (rfl | rfl)
        · exact ⟨fun h => G₁.graph.ne_of_adj ((hz₁ x₁).mpr (Or.inl rfl)) (by rw [← hf₁'_z₁', h, hfx₁']),
            Or.inl hfx₁'⟩
        · exact ⟨fun h => G₁.graph.ne_of_adj ((hz₁ y₁).mpr (Or.inr rfl)) (by rw [← hf₁'_z₁', h, hfy₁']),
            Or.inr hfy₁'⟩
    · intro a b
      rw [hadj₂]
      have hne : f₂ a ≠ f₂ b ↔ a ≠ b := by
        constructor
        · intro h hab; exact h (by rw [hab])
        · intro h hab; exact h (f₂.injective hab)
      rw [hadj₁, hadj₁, hadj₁]
      show (a ≠ b ∧ ((f₂ a ≠ f₂ b ∧ (G₁.graph.Adj (f₁ (f₂ a)) (f₁ (f₂ b)) ∨
        G₁.graph.Adj (f₁ (f₂ a)) z₁ ∧ G₁.graph.Adj (f₁ (f₂ b)) z₁)) ∨
        (f₂ a ≠ z₂ ∧ (G₁.graph.Adj (f₁ (f₂ a)) (f₁ z₂) ∨ G₁.graph.Adj (f₁ (f₂ a)) z₁ ∧ G₁.graph.Adj (f₁ z₂) z₁)) ∧
        (f₂ b ≠ z₂ ∧ (G₁.graph.Adj (f₁ (f₂ b)) (f₁ z₂) ∨ G₁.graph.Adj (f₁ (f₂ b)) z₁ ∧ G₁.graph.Adj (f₁ z₂) z₁)))) ↔
        a ≠ b ∧ ((f₂' a ≠ f₂' b ∧ (G₁.graph.Adj (f₁' (f₂' a)) (f₁' (f₂' b)) ∨
          G₁.graph.Adj (f₁' (f₂' a)) (f₁ z₂) ∧ G₁.graph.Adj (f₁' (f₂' b)) (f₁ z₂))) ∨
          (f₂' a ≠ z₁' ∧ (G₁.graph.Adj (f₁' (f₂' a)) (f₁' z₁') ∨
            G₁.graph.Adj (f₁' (f₂' a)) (f₁ z₂) ∧ G₁.graph.Adj (f₁' z₁') (f₁ z₂))) ∧
          (f₂' b ≠ z₁' ∧ (G₁.graph.Adj (f₁' (f₂' b)) (f₁' z₁') ∨
            G₁.graph.Adj (f₁' (f₂' b)) (f₁ z₂) ∧ G₁.graph.Adj (f₁' z₁') (f₁ z₂))))
      have hfa_ne_z₂ : f₂ a ≠ z₂ := fun h => by
        have : f₂ a ∈ Set.range f₂ := ⟨a, rfl⟩; rw [hrange₂] at this; exact this h
      have hfb_ne_z₂ : f₂ b ≠ z₂ := fun h => by
        have : f₂ b ∈ Set.range f₂ := ⟨b, rfl⟩; rw [hrange₂] at this; exact this h
      have hfa'_ne_z₁' : f₂' a ≠ z₁' := fun h => by
        have : f₂' a ∈ Set.range f₂' := ⟨a, rfl⟩; rw [hrange₂'] at this; exact this h
      have hfb'_ne_z₁' : f₂' b ≠ z₁' := fun h => by
        have : f₂' b ∈ Set.range f₂' := ⟨b, rfl⟩; rw [hrange₂'] at this; exact this h
      have hno2 : ¬ G₁.graph.Adj z₁ (f₁ z₂) := fun h => hna_z₂_z₁ (G₁.graph.adj_symm h)
      have hne' : f₂' a ≠ f₂' b ↔ a ≠ b := by
        constructor
        · intro h hab; exact h (by rw [hab])
        · intro h hab; exact h (f₂'.injective hab)
      simp only [hf₁'_f₂', hf₁'_z₁', hna_z₂_z₁, hno2, and_false, or_false,
        hfa_ne_z₂, hfb_ne_z₂, hfa'_ne_z₁', hfb'_ne_z₁', true_and, ne_eq, hne, hne']
      tauto
  · -- Case B1: G₁.Adj (f₁ z₂) z₁, G₁.Adj (f₁ x₂) z₁, p = z₁, q = f₁ y₂
    subst p
    -- In G₂', z₁' has neighbors x₂' and y₂'
    have hx₂_ne : f₁ x₂ ≠ f₁ z₂ := fun h => by
      have : G₂.graph.Adj z₂ x₂ := (hz₂ x₂).mpr (Or.inl rfl)
      exact G₂.graph.ne_of_adj this (f₁.injective h.symm)
    have hy₂_ne : f₁ y₂ ≠ f₁ z₂ := fun h => by
      have : G₂.graph.Adj z₂ y₂ := (hz₂ y₂).mpr (Or.inr rfl)
      exact G₂.graph.ne_of_adj this (f₁.injective h.symm)
    let x₂' : Fin G₂'.order := eqv.symm ⟨f₁ x₂, hx₂_ne⟩
    let y₂' : Fin G₂'.order := eqv.symm ⟨f₁ y₂, hy₂_ne⟩
    have hfx₂' : f₁' x₂' = f₁ x₂ := by rw [hf₁'_apply]; simp [x₂']
    have hfy₂' : f₁' y₂' = f₁ y₂ := by rw [hf₁'_apply]; simp [y₂']
    have hna_y₂_z₁ : ¬ G₁.graph.Adj (f₁ y₂) z₁ := fun h => hna_pq (G₁.graph.adj_symm h)
    have hna_x₂_z₂ : ¬ G₁.graph.Adj (f₁ x₂) (f₁ z₂) := fun h => by
      rcases (hfz₂_nbr (f₁ x₂)).mp (G₁.graph.adj_symm h) with h1 | h1
      · exact hfx₂_ne_z₁ h1
      · exact hx₂y₂ (f₁.injective h1)
    have hadj_y₂_z₂ : G₁.graph.Adj (f₁ y₂) (f₁ z₂) := G₁.graph.adj_symm ((hfz₂_nbr (f₁ y₂)).mpr (Or.inr rfl))
    -- Note: neighbors of z₁ in G₁ are f₁ z₂ and f₁ x₂!
    have hz₁_exact : ∀ w, G₁.graph.Adj z₁ w ↔ w = f₁ z₂ ∨ w = f₁ x₂ := by
      have h1 : f₁ z₂ = x₁ ∨ f₁ z₂ = y₁ := (hz₁ (f₁ z₂)).mp (G₁.graph.adj_symm hadj_z₂_z₁)
      have h2 : f₁ x₂ = x₁ ∨ f₁ x₂ = y₁ := (hz₁ (f₁ x₂)).mp (G₁.graph.adj_symm hadj_x₂_z₁)
      intro w; rw [hz₁]
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact (hx₂_ne (h2.trans h1.symm)).elim
      · rw [h1, h2]
      · rw [h1, h2, or_comm]
      · exact (hx₂_ne (h2.trans h1.symm)).elim
    refine ⟨z₁', x₂', y₂', fun h => hx₂y₂ (f₁.injective (by rw [← hfx₂', ← hfy₂', h])), ?_, ?_, f₂', hrange₂', ?_⟩
    · rintro ⟨_, h1 | ⟨h2, _⟩⟩
      · rw [hfx₂', hfy₂'] at h1; exact hna₁_x₂y₂ h1
      · rw [hfx₂'] at h2; exact hna_x₂_z₂ h2
    · intro w
      show (z₁' ≠ w ∧ (G₁.graph.Adj (f₁' z₁') (f₁' w) ∨
        G₁.graph.Adj (f₁' z₁') (f₁ z₂) ∧ G₁.graph.Adj (f₁' w) (f₁ z₂))) ↔ w = x₂' ∨ w = y₂'
      rw [hf₁'_z₁']
      constructor
      · rintro ⟨hwz, h1 | ⟨_, h3⟩⟩
        · rcases (hz₁_exact (f₁' w)).mp h1 with h | h
          · exact ((eqv w).2 h).elim
          · left; exact f₁'.injective (h.trans hfx₂'.symm)
        · rcases (hfz₂_nbr (f₁' w)).mp (G₁.graph.adj_symm h3) with h | h
          · exact (hwz (f₁'.injective (hf₁'_z₁'.trans h.symm))).elim
          · right; exact f₁'.injective (h.trans hfy₂'.symm)
      · rintro (rfl | rfl)
        · refine ⟨fun h => hfx₂_ne_z₁ (by rw [← hfx₂', ← h, hf₁'_z₁']),
            Or.inl (by rw [hfx₂']; exact G₁.graph.adj_symm hadj_x₂_z₁)⟩
        · refine ⟨fun h => hfy₂_ne_z₁ (by rw [← hfy₂', ← h, hf₁'_z₁']),
            Or.inr ⟨G₁.graph.adj_symm hadj_z₂_z₁, by rw [hfy₂']; exact hadj_y₂_z₂⟩⟩
    · intro a b
      rw [hadj₂]
      have hfa_ne_z₂ : f₂ a ≠ z₂ := fun h => by
        have : f₂ a ∈ Set.range f₂ := ⟨a, rfl⟩; rw [hrange₂] at this; exact this h
      have hfb_ne_z₂ : f₂ b ≠ z₂ := fun h => by
        have : f₂ b ∈ Set.range f₂ := ⟨b, rfl⟩; rw [hrange₂] at this; exact this h
      have hfa'_ne_z₁' : f₂' a ≠ z₁' := fun h => by
        have : f₂' a ∈ Set.range f₂' := ⟨a, rfl⟩; rw [hrange₂'] at this; exact this h
      have hfb'_ne_z₁' : f₂' b ≠ z₁' := fun h => by
        have : f₂' b ∈ Set.range f₂' := ⟨b, rfl⟩; rw [hrange₂'] at this; exact this h
      have hne : f₂ a ≠ f₂ b ↔ a ≠ b := by
        constructor
        · intro h hab; exact h (by rw [hab])
        · intro h hab; exact h (f₂.injective hab)
      have hne' : f₂' a ≠ f₂' b ↔ a ≠ b := by
        constructor
        · intro h hab; exact h (by rw [hab])
        · intro h hab; exact h (f₂'.injective hab)
      rw [hadj₁, hadj₁, hadj₁]
      show (a ≠ b ∧ ((f₂ a ≠ f₂ b ∧ (G₁.graph.Adj (f₁ (f₂ a)) (f₁ (f₂ b)) ∨
        G₁.graph.Adj (f₁ (f₂ a)) z₁ ∧ G₁.graph.Adj (f₁ (f₂ b)) z₁)) ∨
        (f₂ a ≠ z₂ ∧ (G₁.graph.Adj (f₁ (f₂ a)) (f₁ z₂) ∨ G₁.graph.Adj (f₁ (f₂ a)) z₁ ∧ G₁.graph.Adj (f₁ z₂) z₁)) ∧
        (f₂ b ≠ z₂ ∧ (G₁.graph.Adj (f₁ (f₂ b)) (f₁ z₂) ∨ G₁.graph.Adj (f₁ (f₂ b)) z₁ ∧ G₁.graph.Adj (f₁ z₂) z₁)))) ↔
        a ≠ b ∧ ((f₂' a ≠ f₂' b ∧ (G₁.graph.Adj (f₁' (f₂' a)) (f₁' (f₂' b)) ∨
          G₁.graph.Adj (f₁' (f₂' a)) (f₁ z₂) ∧ G₁.graph.Adj (f₁' (f₂' b)) (f₁ z₂))) ∨
          (f₂' a ≠ z₁' ∧ (G₁.graph.Adj (f₁' (f₂' a)) (f₁' z₁') ∨
            G₁.graph.Adj (f₁' (f₂' a)) (f₁ z₂) ∧ G₁.graph.Adj (f₁' z₁') (f₁ z₂))) ∧
          (f₂' b ≠ z₁' ∧ (G₁.graph.Adj (f₁' (f₂' b)) (f₁' z₁') ∨
            G₁.graph.Adj (f₁' (f₂' b)) (f₁ z₂) ∧ G₁.graph.Adj (f₁' z₁') (f₁ z₂))))
      have hz₁z₂ : G₁.graph.Adj z₁ (f₁ z₂) := G₁.graph.adj_symm hadj_z₂_z₁
      simp only [hf₁'_f₂', hf₁'_z₁', hadj_z₂_z₁, hz₁z₂, and_true,
        hfa_ne_z₂, hfb_ne_z₂, hfa'_ne_z₁', hfb'_ne_z₁', true_and, ne_eq, hne, hne']
      tauto
  · -- Case B2: G₁.Adj (f₁ z₂) z₁, G₁.Adj (f₁ y₂) z₁, p = z₁, q = f₁ x₂ (symmetric to B1)
    subst p
    have hx₂_ne : f₁ x₂ ≠ f₁ z₂ := fun h => by
      have : G₂.graph.Adj z₂ x₂ := (hz₂ x₂).mpr (Or.inl rfl)
      exact G₂.graph.ne_of_adj this (f₁.injective h.symm)
    have hy₂_ne : f₁ y₂ ≠ f₁ z₂ := fun h => by
      have : G₂.graph.Adj z₂ y₂ := (hz₂ y₂).mpr (Or.inr rfl)
      exact G₂.graph.ne_of_adj this (f₁.injective h.symm)
    let x₂' : Fin G₂'.order := eqv.symm ⟨f₁ x₂, hx₂_ne⟩
    let y₂' : Fin G₂'.order := eqv.symm ⟨f₁ y₂, hy₂_ne⟩
    have hfx₂' : f₁' x₂' = f₁ x₂ := by rw [hf₁'_apply]; simp [x₂']
    have hfy₂' : f₁' y₂' = f₁ y₂ := by rw [hf₁'_apply]; simp [y₂']
    have hna_y₂_z₂ : ¬ G₁.graph.Adj (f₁ y₂) (f₁ z₂) := fun h => by
      rcases (hfz₂_nbr (f₁ y₂)).mp (G₁.graph.adj_symm h) with h1 | h1
      · exact hfy₂_ne_z₁ h1
      · exact hx₂y₂ (f₁.injective h1.symm)
    have hadj_x₂_z₂ : G₁.graph.Adj (f₁ x₂) (f₁ z₂) := G₁.graph.adj_symm ((hfz₂_nbr (f₁ x₂)).mpr (Or.inr rfl))
    have hz₁_exact : ∀ w, G₁.graph.Adj z₁ w ↔ w = f₁ z₂ ∨ w = f₁ y₂ := by
      have h1 : f₁ z₂ = x₁ ∨ f₁ z₂ = y₁ := (hz₁ (f₁ z₂)).mp (G₁.graph.adj_symm hadj_z₂_z₁)
      have h2 : f₁ y₂ = x₁ ∨ f₁ y₂ = y₁ := (hz₁ (f₁ y₂)).mp (G₁.graph.adj_symm hadj_y₂_z₁)
      intro w; rw [hz₁]
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact (hy₂_ne (h2.trans h1.symm)).elim
      · rw [h1, h2]
      · rw [h1, h2, or_comm]
      · exact (hy₂_ne (h2.trans h1.symm)).elim
    refine ⟨z₁', x₂', y₂', fun h => hx₂y₂ (f₁.injective (by rw [← hfx₂', ← hfy₂', h])), ?_, ?_, f₂', hrange₂', ?_⟩
    · rintro ⟨_, h1 | ⟨_, h3⟩⟩
      · rw [hfx₂', hfy₂'] at h1; exact hna₁_x₂y₂ h1
      · rw [hfy₂'] at h3; exact hna_y₂_z₂ h3
    · intro w
      show (z₁' ≠ w ∧ (G₁.graph.Adj (f₁' z₁') (f₁' w) ∨
        G₁.graph.Adj (f₁' z₁') (f₁ z₂) ∧ G₁.graph.Adj (f₁' w) (f₁ z₂))) ↔ w = x₂' ∨ w = y₂'
      rw [hf₁'_z₁']
      constructor
      · rintro ⟨hwz, h1 | ⟨_, h3⟩⟩
        · rcases (hz₁_exact (f₁' w)).mp h1 with h | h
          · exact ((eqv w).2 h).elim
          · right; exact f₁'.injective (h.trans hfy₂'.symm)
        · rcases (hfz₂_nbr (f₁' w)).mp (G₁.graph.adj_symm h3) with h | h
          · exact (hwz (f₁'.injective (hf₁'_z₁'.trans h.symm))).elim
          · left; exact f₁'.injective (h.trans hfx₂'.symm)
      · rintro (rfl | rfl)
        · refine ⟨fun h => hfx₂_ne_z₁ (by rw [← hfx₂', ← h, hf₁'_z₁']),
            Or.inr ⟨G₁.graph.adj_symm hadj_z₂_z₁, by rw [hfx₂']; exact hadj_x₂_z₂⟩⟩
        · refine ⟨fun h => hfy₂_ne_z₁ (by rw [← hfy₂', ← h, hf₁'_z₁']),
            Or.inl (by rw [hfy₂']; exact G₁.graph.adj_symm hadj_y₂_z₁)⟩
    · intro a b
      rw [hadj₂]
      have hfa_ne_z₂ : f₂ a ≠ z₂ := fun h => by
        have : f₂ a ∈ Set.range f₂ := ⟨a, rfl⟩; rw [hrange₂] at this; exact this h
      have hfb_ne_z₂ : f₂ b ≠ z₂ := fun h => by
        have : f₂ b ∈ Set.range f₂ := ⟨b, rfl⟩; rw [hrange₂] at this; exact this h
      have hfa'_ne_z₁' : f₂' a ≠ z₁' := fun h => by
        have : f₂' a ∈ Set.range f₂' := ⟨a, rfl⟩; rw [hrange₂'] at this; exact this h
      have hfb'_ne_z₁' : f₂' b ≠ z₁' := fun h => by
        have : f₂' b ∈ Set.range f₂' := ⟨b, rfl⟩; rw [hrange₂'] at this; exact this h
      have hne : f₂ a ≠ f₂ b ↔ a ≠ b := by
        constructor
        · intro h hab; exact h (by rw [hab])
        · intro h hab; exact h (f₂.injective hab)
      have hne' : f₂' a ≠ f₂' b ↔ a ≠ b := by
        constructor
        · intro h hab; exact h (by rw [hab])
        · intro h hab; exact h (f₂'.injective hab)
      rw [hadj₁, hadj₁, hadj₁]
      show (a ≠ b ∧ ((f₂ a ≠ f₂ b ∧ (G₁.graph.Adj (f₁ (f₂ a)) (f₁ (f₂ b)) ∨
        G₁.graph.Adj (f₁ (f₂ a)) z₁ ∧ G₁.graph.Adj (f₁ (f₂ b)) z₁)) ∨
        (f₂ a ≠ z₂ ∧ (G₁.graph.Adj (f₁ (f₂ a)) (f₁ z₂) ∨ G₁.graph.Adj (f₁ (f₂ a)) z₁ ∧ G₁.graph.Adj (f₁ z₂) z₁)) ∧
        (f₂ b ≠ z₂ ∧ (G₁.graph.Adj (f₁ (f₂ b)) (f₁ z₂) ∨ G₁.graph.Adj (f₁ (f₂ b)) z₁ ∧ G₁.graph.Adj (f₁ z₂) z₁)))) ↔
        a ≠ b ∧ ((f₂' a ≠ f₂' b ∧ (G₁.graph.Adj (f₁' (f₂' a)) (f₁' (f₂' b)) ∨
          G₁.graph.Adj (f₁' (f₂' a)) (f₁ z₂) ∧ G₁.graph.Adj (f₁' (f₂' b)) (f₁ z₂))) ∨
          (f₂' a ≠ z₁' ∧ (G₁.graph.Adj (f₁' (f₂' a)) (f₁' z₁') ∨
            G₁.graph.Adj (f₁' (f₂' a)) (f₁ z₂) ∧ G₁.graph.Adj (f₁' z₁') (f₁ z₂))) ∧
          (f₂' b ≠ z₁' ∧ (G₁.graph.Adj (f₁' (f₂' b)) (f₁' z₁') ∨
            G₁.graph.Adj (f₁' (f₂' b)) (f₁ z₂) ∧ G₁.graph.Adj (f₁' z₁') (f₁ z₂))))
      have hz₁z₂ : G₁.graph.Adj z₁ (f₁ z₂) := G₁.graph.adj_symm hadj_z₂_z₁
      simp only [hf₁'_f₂', hf₁'_z₁', hadj_z₂_z₁, hz₁z₂, and_true,
        hfa_ne_z₂, hfb_ne_z₂, hfa'_ne_z₁', hfb'_ne_z₁', true_and, ne_eq, hne, hne']
      tauto

lemma isSubdivision_exists_emb {H S : FiniteGraph} (h : IsSubdivision H S) :
    ∃ ι : Fin H.order ↪ Fin S.order,
      (∀ a, degree S (ι a) = degree H a) ∧
      (∀ z, z ∉ Set.range ι →
        degree S z = 2 ∧ ∃ S' f, SuppressionAt S S' z f ∧ IsSubdivision H S') := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    refine ⟨Function.Embedding.refl _, fun _ => rfl, fun z hz => ?_⟩
    exact (hz ⟨z, rfl⟩).elim
  | @head S₁ S₂ hstep hrest ih =>
    rcases ih with ⟨ι₂, hdeg₂, hsup₂⟩
    rcases hstep with hs | he
    · rw [suppression_iff_exists_at] at hs
      rcases hs with ⟨z₁, f₁, hs₁⟩
      refine ⟨ι₂.trans f₁, ?_, ?_⟩
      · intro a
        simp only [Function.Embedding.trans_apply]
        rw [← suppressionAt_degree_preserved hs₁, hdeg₂ a]
      · intro z hz
        by_cases hzz : z = z₁
        · subst hzz
          exact ⟨suppressionAt_degree_z hs₁, S₂, f₁, hs₁, hrest⟩
        · rcases suppressionAt_surj_ne_z hs₁ hzz with ⟨z₂, rfl⟩
          have hz₂ : z₂ ∉ Set.range ι₂ := by
            rintro ⟨a, ha⟩
            exact hz ⟨a, by simp [ha]⟩
          rcases hsup₂ z₂ hz₂ with ⟨hdegz₂, S₃, f₂, hs₂, hsub₃⟩
          rcases suppression_diamond hs₁ hs₂ with ⟨S₂', f₁', hs₁', hs₂'⟩
          refine ⟨?_, S₂', f₁', hs₁', Relation.ReflTransGen.head (Or.inl hs₂') hsub₃⟩
          rw [← suppressionAt_degree_preserved hs₁, hdegz₂]
    · obtain ⟨e⟩ := he
      refine ⟨ι₂.trans e.symm.toEmbedding.toEmbedding, ?_, ?_⟩
      · intro a
        simp only [Function.Embedding.trans_apply]
        have h1 : e (e.symm.toEmbedding.toEmbedding (ι₂ a)) = ι₂ a := e.apply_symm_apply (ι₂ a)
        rw [← degree_iso e, h1, hdeg₂ a]
      · intro z hz
        have hez : e z ∉ Set.range ι₂ := by
          rintro ⟨a, ha⟩
          exact hz ⟨a, by simp [ha]⟩
        rcases hsup₂ (e z) hez with ⟨hdegz, S', f', hs', hsub'⟩
        have hs1 := suppressionAt_iso hs' e.symm (RelIso.refl _)
        have hzz : e.symm (e z) = z := e.symm_apply_apply z
        rw [hzz] at hs1
        exact ⟨by rw [← degree_iso e, hdegz], S', _, hs1, hsub'⟩

lemma isSubdivision_max_deg {H S : FiniteGraph} {k : ℕ} (hk : 2 ≤ k)
    (h : IsSubdivision H S) (hdeg : ∀ u, degree H u ≤ k) : ∀ v, degree S v ≤ k := by
  rcases isSubdivision_exists_emb h with ⟨ι, hdegι, hsup⟩
  intro v
  by_cases hv : v ∈ Set.range ι
  · rcases hv with ⟨a, rfl⟩
    rw [hdegι a]
    exact hdeg a
  · rw [(hsup v hv).1]
    exact hk

/-! ### Pullback along a contraction and degree <= 2 uncontraction -/

lemma pullback_contraction {G G₁ S : FiniteGraph} {u v : Fin G.order}
    (hc : ContractEdge G G₁ u v) (emb : S.graph ↪g G₁.graph) :
    Nonempty (S.graph ↪g G.graph) ∨
      ∃ G' : FiniteGraph, Nonempty (G'.graph ↪g G.graph) ∧
        ∃ u' v' : Fin G'.order, ContractEdge G' S u' v' := by
  rcases hc with ⟨hadj, f, hsurj, hker, hmap⟩
  have hfu : f u = f v := (hker u v).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  by_cases hmem : f u ∈ Set.range emb
  · right
    let P : Set (Fin G.order) := {x | f x ∈ Set.range emb}
    let G' := toFiniteGraph (G.graph.induce P)
    let isoG' := toFiniteGraphIso (G.graph.induce P)
    have hEmbG' : G'.graph ↪g G.graph := isoG'.toEmbedding.trans (SimpleGraph.Embedding.induce P)
    have huP : u ∈ P := hmem
    have hvP : v ∈ P := by change f v ∈ Set.range emb; rwa [← hfu]
    let u' : Fin G'.order := isoG'.symm ⟨u, huP⟩
    let v' : Fin G'.order := isoG'.symm ⟨v, hvP⟩
    have hu'_eq : (isoG' u').1 = u := by simp [u']
    have hv'_eq : (isoG' v').1 = v := by simp [v']
    let f' : Fin G'.order → Fin S.order := fun x =>
      Classical.choose (show f (isoG' x).1 ∈ Set.range emb from (isoG' x).2)
    have hf' : ∀ x, emb (f' x) = f (isoG' x).1 := fun x =>
      Classical.choose_spec (show f (isoG' x).1 ∈ Set.range emb from (isoG' x).2)
    refine ⟨G', ⟨hEmbG'⟩, u', v', ?_, f', ?_, ?_, ?_⟩
    · show G'.graph.Adj u' v'
      rw [← isoG'.map_rel_iff]
      show G.graph.Adj (isoG' u').1 (isoG' v').1
      rw [hu'_eq, hv'_eq]
      exact hadj
    · intro a
      rcases hsurj (emb a) with ⟨x, hx⟩
      have hxP : x ∈ P := ⟨a, hx.symm⟩
      refine ⟨isoG'.symm ⟨x, hxP⟩, emb.injective ?_⟩
      rw [hf']; simp [hx]
    · intro x y
      rw [← emb.injective.eq_iff, hf', hf', hker]
      have h1 : (isoG' x).1 = (isoG' y).1 ↔ x = y := by
        constructor
        · intro h; exact isoG'.injective (Subtype.ext h)
        · intro h; rw [h]
      have h2 : (isoG' x).1 = u ↔ x = u' := by
        rw [← hu'_eq]
        constructor
        · intro h; exact isoG'.injective (Subtype.ext h)
        · intro h; rw [h]
      have h3 : (isoG' y).1 = v ↔ y = v' := by
        rw [← hv'_eq]
        constructor
        · intro h; exact isoG'.injective (Subtype.ext h)
        · intro h; rw [h]
      have h4 : (isoG' x).1 = v ↔ x = v' := by
        rw [← hv'_eq]
        constructor
        · intro h; exact isoG'.injective (Subtype.ext h)
        · intro h; rw [h]
      have h5 : (isoG' y).1 = u ↔ y = u' := by
        rw [← hu'_eq]
        constructor
        · intro h; exact isoG'.injective (Subtype.ext h)
        · intro h; rw [h]
      rw [h1, h2, h3, h4, h5]
    · intro a b
      rw [← emb.map_rel_iff, hmap]
      have hne : emb a ≠ emb b ↔ a ≠ b := by
        constructor
        · intro h hab; exact h (by rw [hab])
        · intro h hab; exact h (emb.injective hab)
      rw [hne]
      constructor
      · rintro ⟨hab, x, y, hx, hy, hxy⟩
        have hxP : x ∈ P := ⟨a, hx.symm⟩
        have hyP : y ∈ P := ⟨b, hy.symm⟩
        refine ⟨hab, isoG'.symm ⟨x, hxP⟩, isoG'.symm ⟨y, hyP⟩, ?_, ?_, ?_⟩
        · exact emb.injective (by rw [hf']; simp [hx])
        · exact emb.injective (by rw [hf']; simp [hy])
        · rw [← isoG'.map_rel_iff]; simp [hxy]
      · rintro ⟨hab, x, y, hx, hy, hxy⟩
        refine ⟨hab, (isoG' x).1, (isoG' y).1, by rw [← hf', hx], by rw [← hf', hy], ?_⟩
        exact isoG'.map_rel_iff.mpr hxy
  · left
    let g : Fin S.order → Fin G.order := fun a => Classical.choose (hsurj (emb a))
    have hg : ∀ a, f (g a) = emb a := fun a => Classical.choose_spec (hsurj (emb a))
    have hgu : ∀ a, g a ≠ u := fun a h => hmem ⟨a, by rw [← hg a, h]⟩
    have hgv : ∀ a, g a ≠ v := fun a h => hmem ⟨a, by rw [← hg a, h, ← hfu]⟩
    refine ⟨{ toFun := g, inj' := ?_, map_rel_iff' := ?_ }⟩
    · intro a b hab
      exact emb.injective (by rw [← hg a, ← hg b, hab])
    · intro a b
      change G.graph.Adj (g a) (g b) ↔ S.graph.Adj a b
      rw [← emb.map_rel_iff, hmap]
      constructor
      · intro hab
        have hne : emb a ≠ emb b := fun h => by
          have h1 : f (g a) = f (g b) := by rw [hg, hg, h]
          rcases (hker (g a) (g b)).mp h1 with h2 | ⟨h2, _⟩ | ⟨h2, _⟩
          · exact G.graph.ne_of_adj hab h2
          · exact hgu a h2
          · exact hgv a h2
        exact ⟨hne, g a, g b, hg a, hg b, hab⟩
      · rintro ⟨_, x, y, hx, hy, hxy⟩
        have hxg : x = g a := by
          rcases (hker x (g a)).mp (hx.trans (hg a).symm) with h | ⟨_, h2⟩ | ⟨_, h2⟩
          · exact h
          · exact (hgv a h2).elim
          · exact (hgu a h2).elim
        have hyg : y = g b := by
          rcases (hker y (g b)).mp (hy.trans (hg b).symm) with h | ⟨_, h2⟩ | ⟨_, h2⟩
          · exact h
          · exact (hgv b h2).elim
          · exact (hgu b h2).elim
        rwa [← hxg, ← hyg]

lemma uncontract_deg_le_two {G S : FiniteGraph} {u v : Fin G.order}
    (hadj : G.graph.Adj u v) (f : Fin G.order → Fin S.order)
    (hsurj : Function.Surjective f)
    (hker : ∀ x y, f x = f y ↔ x = y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u))
    (hmap : ∀ a b, S.graph.Adj a b ↔ a ≠ b ∧ ∃ x y, f x = a ∧ f y = b ∧ G.graph.Adj x y)
    (hwdeg : degree S (f u) ≤ 2) :
    Nonempty (S.graph ↪g G.graph) ∨ Suppression G S := by
  have hfu : f u = f v := (hker u v).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  let pre : Fin S.order → Fin G.order := fun a => Classical.choose (hsurj a)
  have hpre : ∀ a, f (pre a) = a := fun a => Classical.choose_spec (hsurj a)
  have hpre_unique : ∀ a x, a ≠ f u → f x = a → x = pre a := fun a x ha hx => by
    rcases (hker x (pre a)).mp (hx.trans (hpre a).symm) with h | ⟨h1, _⟩ | ⟨h1, _⟩
    · exact h
    · exact (ha (by rw [← hx, h1])).elim
    · exact (ha (by rw [← hx, h1, ← hfu])).elim
  by_cases hall_u : ∀ a, S.graph.Adj (f u) a → G.graph.Adj u (pre a)
  · left
    let g : Fin S.order → Fin G.order := fun a => if a = f u then u else pre a
    have hg_f : ∀ a, f (g a) = a := fun a => by
      by_cases ha : a = f u <;> simp [g, ha, hpre]
    refine ⟨{ toFun := g, inj' := fun a b h => by rw [← hg_f a, ← hg_f b, h], map_rel_iff' := ?_ }⟩
    intro a b
    change G.graph.Adj (g a) (g b) ↔ S.graph.Adj a b
    by_cases ha : a = f u <;> by_cases hb : b = f u
    · subst ha; subst hb; simp [g]
    · subst ha
      simp only [g, ↓reduceIte, hb]
      constructor
      · intro h
        exact (hmap (f u) b).mpr ⟨fun h2 => hb h2.symm, u, pre b, rfl, hpre b, h⟩
      · exact hall_u b
    · subst hb
      simp only [g, ha, ↓reduceIte]
      constructor
      · intro h
        exact (hmap a (f u)).mpr ⟨ha, pre a, u, hpre a, rfl, h⟩
      · intro h
        exact G.graph.adj_symm (hall_u a (S.graph.adj_symm h))
    · simp only [g, ha, hb, ↓reduceIte]
      rw [hmap]
      constructor
      · intro h
        exact ⟨fun hab => G.graph.ne_of_adj h (by rw [hab]), pre a, pre b, hpre a, hpre b, h⟩
      · rintro ⟨_, x, y, hx, hy, hxy⟩
        rw [← hpre_unique a x ha hx, ← hpre_unique b y hb hy]
        exact hxy
  · by_cases hall_v : ∀ a, S.graph.Adj (f u) a → G.graph.Adj v (pre a)
    · left
      let g : Fin S.order → Fin G.order := fun a => if a = f u then v else pre a
      have hg_f : ∀ a, f (g a) = a := fun a => by
        by_cases ha : a = f u
        · dsimp only [g]; rw [if_pos ha, ← hfu, ha]
        · dsimp only [g]; rw [if_neg ha, hpre]
      refine ⟨{ toFun := g, inj' := fun a b h => by rw [← hg_f a, ← hg_f b, h], map_rel_iff' := ?_ }⟩
      intro a b
      change G.graph.Adj (g a) (g b) ↔ S.graph.Adj a b
      by_cases ha : a = f u <;> by_cases hb : b = f u
      · subst ha; subst hb; simp [g]
      · subst ha
        simp only [g, ↓reduceIte, hb]
        constructor
        · intro h
          exact (hmap (f u) b).mpr ⟨fun h2 => hb h2.symm, v, pre b, hfu.symm, hpre b, h⟩
        · exact hall_v b
      · subst hb
        simp only [g, ha, ↓reduceIte]
        constructor
        · intro h
          exact (hmap a (f u)).mpr ⟨ha, pre a, v, hpre a, hfu.symm, h⟩
        · intro h
          exact G.graph.adj_symm (hall_v a (S.graph.adj_symm h))
      · simp only [g, ha, hb, ↓reduceIte]
        rw [hmap]
        constructor
        · intro h
          exact ⟨fun hab => G.graph.ne_of_adj h (by rw [hab]), pre a, pre b, hpre a, hpre b, h⟩
        · rintro ⟨_, x, y, hx, hy, hxy⟩
          rw [← hpre_unique a x ha hx, ← hpre_unique b y hb hy]
          exact hxy
    · right
      push_neg at hall_u hall_v
      rcases hall_u with ⟨y₁, hy₁_adj, hy₁_nu⟩
      rcases hall_v with ⟨y₂, hy₂_adj, hy₂_nv⟩
      have hy₁_ne : y₁ ≠ f u := (S.graph.ne_of_adj hy₁_adj).symm
      have hy₂_ne : y₂ ≠ f u := (S.graph.ne_of_adj hy₂_adj).symm
      have hy₁_v : G.graph.Adj v (pre y₁) := by
        rcases (hmap (f u) y₁).mp hy₁_adj with ⟨_, x, y, hx, hy, hxy⟩
        have hy_eq : y = pre y₁ := hpre_unique y₁ y hy₁_ne hy
        subst hy_eq
        rcases (hker x u).mp hx with rfl | ⟨_, h2⟩ | ⟨rfl, _⟩
        · exact (hy₁_nu hxy).elim
        · exact (G.graph.ne_of_adj hadj h2).elim
        · exact hxy
      have hy₂_u : G.graph.Adj u (pre y₂) := by
        rcases (hmap (f u) y₂).mp hy₂_adj with ⟨_, x, y, hx, hy, hxy⟩
        have hy_eq : y = pre y₂ := hpre_unique y₂ y hy₂_ne hy
        subst hy_eq
        rcases (hker x u).mp hx with rfl | ⟨_, h2⟩ | ⟨rfl, _⟩
        · exact hxy
        · exact (G.graph.ne_of_adj hadj h2).elim
        · exact (hy₂_nv hxy).elim
      have hy₁₂ : y₁ ≠ y₂ := fun h => hy₁_nu (by rw [h]; exact hy₂_u)
      have hnbr_w : ∀ a, S.graph.Adj (f u) a → a = y₁ ∨ a = y₂ := by
        rw [degree_eq_card_neighborFinset] at hwdeg
        have hsub : ({y₁, y₂} : Finset (Fin S.order)) ⊆ Finset.univ.filter (S.graph.Adj (f u)) := by
          intro a ha
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases ha with rfl | rfl
          · exact hy₁_adj
          · exact hy₂_adj
        have hcard : ({y₁, y₂} : Finset (Fin S.order)).card = 2 := Finset.card_pair hy₁₂
        have heq : Finset.univ.filter (S.graph.Adj (f u)) = {y₁, y₂} :=
          (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
        intro a ha
        have : a ∈ ({y₁, y₂} : Finset (Fin S.order)) := by
          rw [← heq]; simp [ha]
        simpa using this
      -- Suppress u in G to get S!
      let g : Fin S.order ↪ Fin G.order :=
        { toFun := fun a => if a = f u then v else pre a
          inj' := fun a b h => by
            have hg_f : ∀ c, f (if c = f u then v else pre c) = c := fun c => by
              by_cases hc : c = f u
              · rw [if_pos hc, ← hfu, hc]
              · rw [if_neg hc, hpre]
            rw [← hg_f a, ← hg_f b]
            exact congrArg f h }
      have hg_apply : ∀ a, g a = if a = f u then v else pre a := fun _ => rfl
      have hg_f : ∀ a, f (g a) = a := fun a => by
        rw [hg_apply]
        by_cases ha : a = f u
        · rw [if_pos ha, ← hfu, ha]
        · rw [if_neg ha, hpre]
      refine ⟨u, pre y₂, v, fun h => hy₂_ne (by rw [← hpre y₂, h, ← hfu]),
        fun h => hy₂_nv (G.graph.adj_symm h), ?_, g, ?_, ?_⟩
      · intro w
        constructor
        · intro hw
          by_cases hwv : w = v
          · right; exact hwv
          · left
            have hwu : w ≠ u := (G.graph.ne_of_adj hw).symm
            have hfw_ne : f w ≠ f u := fun h => by
              rcases (hker w u).mp h with h1 | ⟨_, h2⟩ | ⟨h1, _⟩
              · exact hwu h1
              · exact G.graph.ne_of_adj hadj h2
              · exact hwv h1
            have hadj_fw : S.graph.Adj (f u) (f w) :=
              (hmap (f u) (f w)).mpr ⟨hfw_ne.symm, u, w, rfl, rfl, hw⟩
            rcases hnbr_w (f w) hadj_fw with h1 | h2
            · exfalso
              have : w = pre y₁ := hpre_unique y₁ w hy₁_ne h1
              subst this; exact hy₁_nu hw
            · exact hpre_unique y₂ w hy₂_ne h2
        · rintro (rfl | rfl)
          · exact hy₂_u
          · exact hadj
      · ext w
        simp only [Set.mem_range, Set.mem_setOf_eq, hg_apply]
        constructor
        · rintro ⟨a, rfl⟩ h
          by_cases ha : a = f u
          · rw [if_pos ha] at h
            exact G.graph.ne_of_adj hadj h.symm
          · rw [if_neg ha] at h
            exact ha (by rw [← hpre a, h])
        · intro hwu
          by_cases hwv : w = v
          · exact ⟨f u, by rw [if_pos rfl, hwv]⟩
          · refine ⟨f w, ?_⟩
            have hfw_ne : f w ≠ f u := fun h => by
              rcases (hker w u).mp h with h1 | ⟨_, h2⟩ | ⟨h1, _⟩
              · exact hwu h1
              · exact G.graph.ne_of_adj hadj h2
              · exact hwv h1
            rw [if_neg hfw_ne]
            exact (hpre_unique (f w) w hfw_ne rfl).symm
      · intro a b
        by_cases ha : a = f u <;> by_cases hb : b = f u
        · subst ha; subst hb; simp
        · subst ha
          rw [hg_apply, if_pos rfl, hg_apply, if_neg hb]
          rw [hmap]
          constructor
          · rintro ⟨hne, x, y, hx, hy, hxy⟩
            have hy_eq : y = pre b := hpre_unique b y hb hy
            subst hy_eq
            refine ⟨hne, ?_⟩
            rcases (hker x u).mp hx with rfl | ⟨_, h2⟩ | ⟨rfl, _⟩
            · right; exact ⟨G.graph.adj_symm hadj, G.graph.adj_symm hxy⟩
            · exact (G.graph.ne_of_adj hadj h2).elim
            · left; exact hxy
          · rintro ⟨hne, h1 | ⟨_, h3⟩⟩
            · exact ⟨hne, v, pre b, hfu.symm, hpre b, h1⟩
            · exact ⟨hne, u, pre b, rfl, hpre b, G.graph.adj_symm h3⟩
        · subst hb
          rw [hg_apply, if_neg ha, hg_apply, if_pos rfl]
          rw [hmap]
          constructor
          · rintro ⟨hne, x, y, hx, hy, hxy⟩
            have hx_eq : x = pre a := hpre_unique a x ha hx
            subst hx_eq
            refine ⟨hne, ?_⟩
            rcases (hker y u).mp hy with rfl | ⟨_, h2⟩ | ⟨rfl, _⟩
            · right; exact ⟨hxy, G.graph.adj_symm hadj⟩
            · exact (G.graph.ne_of_adj hadj h2).elim
            · left; exact hxy
          · rintro ⟨hne, h1 | ⟨h2, _⟩⟩
            · exact ⟨hne, pre a, v, hpre a, hfu.symm, h1⟩
            · exact ⟨hne, pre a, u, hpre a, rfl, h2⟩
        · rw [hg_apply, if_neg ha, hg_apply, if_neg hb]
          rw [hmap]
          constructor
          · rintro ⟨hne, x, y, hx, hy, hxy⟩
            refine ⟨hne, Or.inl ?_⟩
            rw [← hpre_unique a x ha hx, ← hpre_unique b y hb hy]
            exact hxy
          · rintro ⟨hne, h1 | ⟨h2, h3⟩⟩
            · exact ⟨hne, pre a, pre b, hpre a, hpre b, h1⟩
            · exfalso
              have ha2 : S.graph.Adj (f u) a :=
                (hmap (f u) a).mpr ⟨Ne.symm ha, u, pre a, rfl, hpre a, G.graph.adj_symm h2⟩
              have hb2 : S.graph.Adj (f u) b :=
                (hmap (f u) b).mpr ⟨Ne.symm hb, u, pre b, rfl, hpre b, G.graph.adj_symm h3⟩
              rcases hnbr_w a ha2 with rfl | rfl
              · exact hy₁_nu (G.graph.adj_symm h2)
              · rcases hnbr_w b hb2 with rfl | rfl
                · exact hy₁_nu (G.graph.adj_symm h3)
                · exact hne rfl

/-! ### Conjunct 2: max degree <= 2 implies HasUniversalImplication -/

lemma conjunct2 (H : FiniteGraph) (hdeg : ∀ u, degree H u ≤ 2) : HasUniversalImplication H := by
  intro G hminor
  induction hminor using Relation.ReflTransGen.head_induction_on with
  | refl => exact isInducedTopologicalMinor_refl H
  | @head G₀ G₁ hstep _ ih =>
    rcases hstep with ⟨u, v, hc⟩ | hemb
    · rcases ih with ⟨S, hsub, ⟨embS⟩⟩
      rcases pullback_contraction hc embS with hembG | ⟨G', ⟨embG'⟩, u', v', hc'⟩
      · exact ⟨S, hsub, hembG⟩
      · have hdegS : ∀ w, degree S w ≤ 2 := isSubdivision_max_deg (le_refl 2) hsub hdeg
        rcases hc' with ⟨hadj', f', hsurj', hker', hmap'⟩
        rcases uncontract_deg_le_two hadj' f' hsurj' hker' hmap' (hdegS (f' u')) with hembS' | hsup
        · obtain ⟨embS'⟩ := hembS'
          exact ⟨S, hsub, ⟨embS'.trans embG'⟩⟩
        · exact ⟨G', Relation.ReflTransGen.head (Or.inl hsup) hsub, ⟨embG'⟩⟩
    · obtain ⟨emb⟩ := hemb
      exact isInducedTopologicalMinor_of_embedding ih emb

/-! ### Conjunct 1: Characterization of HasUniversalImplication -/

lemma lift_suppression_across_contraction {G S S₁ : FiniteGraph} {u v : Fin G.order}
    {z : Fin S.order} {fS : Fin S₁.order ↪ Fin S.order}
    (hadj : G.graph.Adj u v) (f : Fin G.order → Fin S.order)
    (hsurj : Function.Surjective f)
    (hker : ∀ x y, f x = f y ↔ x = y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u))
    (hmap : ∀ a b, S.graph.Adj a b ↔ a ≠ b ∧ ∃ x y, f x = a ∧ f y = b ∧ G.graph.Adj x y)
    (hs : SuppressionAt S S₁ z fS)
    (hz_ne_w : z ≠ f u) (hna_zw : ¬ S.graph.Adj z (f u)) :
    ∃ G₁ : FiniteGraph, Suppression G G₁ ∧ Contraction G₁ S₁ := by
  have hfu : f u = f v := (hker u v).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  rcases hs with ⟨x, y, hxy, hna_xy, hz_nbr, hrangeS, hadjS⟩
  have hx_ne_w : x ≠ f u := fun h => hna_zw (by rw [← h]; exact (hz_nbr x).mpr (Or.inl rfl))
  have hy_ne_w : y ≠ f u := fun h => hna_zw (by rw [← h]; exact (hz_nbr y).mpr (Or.inr rfl))
  let pre : Fin S.order → Fin G.order := fun a => Classical.choose (hsurj a)
  have hpre : ∀ a, f (pre a) = a := fun a => Classical.choose_spec (hsurj a)
  have hpre_unique : ∀ a p, a ≠ f u → f p = a → p = pre a := fun a p ha hp => by
    rcases (hker p (pre a)).mp (hp.trans (hpre a).symm) with h | ⟨h1, _⟩ | ⟨h1, _⟩
    · exact h
    · exact (ha (by rw [← hp, h1])).elim
    · exact (ha (by rw [← hp, h1, ← hfu])).elim
  let z' := pre z
  let x' := pre x
  let y' := pre y
  have hz'_ne_u : z' ≠ u := fun h => hz_ne_w (by rw [← hpre z]; exact congrArg f h)
  have hz'_ne_v : z' ≠ v := fun h => hz_ne_w (by rw [← hpre z, hfu]; exact congrArg f h)
  have hG_adj_z' : ∀ p, G.graph.Adj z' p ↔ p = x' ∨ p = y' := by
    intro p
    constructor
    · intro hp
      have hfp_ne_z : f p ≠ z := fun h => by
        have : p = z' := hpre_unique z p hz_ne_w h
        exact G.graph.ne_of_adj hp this.symm
      have hadj_S : S.graph.Adj z (f p) :=
        (hmap z (f p)).mpr ⟨hfp_ne_z.symm, z', p, hpre z, rfl, hp⟩
      rcases (hz_nbr (f p)).mp hadj_S with h | h
      · left; exact hpre_unique x p hx_ne_w h
      · right; exact hpre_unique y p hy_ne_w h
    · rintro (rfl | rfl)
      · rcases (hmap z x).mp ((hz_nbr x).mpr (Or.inl rfl)) with ⟨_, p, q, hp, hq, hpq⟩
        dsimp only [z', x']
        rwa [← hpre_unique z p hz_ne_w hp, ← hpre_unique x q hx_ne_w hq]
      · rcases (hmap z y).mp ((hz_nbr y).mpr (Or.inr rfl)) with ⟨_, p, q, hp, hq, hpq⟩
        dsimp only [z', y']
        rwa [← hpre_unique z p hz_ne_w hp, ← hpre_unique y q hy_ne_w hq]
  have hna_x'y' : ¬ G.graph.Adj x' y' := fun h =>
    hna_xy ((hmap x y).mpr ⟨hxy, x', y', hpre x, hpre y, h⟩)
  -- Construct G₁ by suppressing z' in G
  let P := {p : Fin G.order // p ≠ z'}
  let eqv : Fin (Fintype.card P) ≃ P := (Fintype.equivFin P).symm
  let fG : Fin (Fintype.card P) ↪ Fin G.order :=
    { toFun := fun a => (eqv a).1
      inj' := fun a b h => eqv.injective (Subtype.ext h) }
  have hfG_apply : ∀ a, fG a = (eqv a).1 := fun _ => rfl
  let G₁ : FiniteGraph :=
    { order := Fintype.card P
      graph :=
        { Adj := fun a b => a ≠ b ∧
            (G.graph.Adj (fG a) (fG b) ∨ (G.graph.Adj (fG a) z' ∧ G.graph.Adj (fG b) z'))
          symm := ⟨fun a b ⟨hne, h⟩ => ⟨hne.symm, by
            rcases h with h1 | ⟨h2, h3⟩
            · exact Or.inl (G.graph.adj_symm h1)
            · exact Or.inr ⟨h3, h2⟩⟩⟩
          loopless := ⟨fun a ⟨hne, _⟩ => hne rfl⟩ } }
  have hsupG : Suppression G G₁ := by
    refine ⟨z', x', y', fun h => hxy (by rw [← hpre x, ← hpre y]; exact congrArg f h), hna_x'y', hG_adj_z', fG, ?_, fun _ _ => Iff.rfl⟩
    ext w
    simp only [Set.mem_range, Set.mem_setOf_eq, hfG_apply]
    constructor
    · rintro ⟨a, rfl⟩; exact (eqv a).2
    · intro hw; exact ⟨eqv.symm ⟨w, hw⟩, by simp⟩
  -- Contraction G₁ S₁ via u₁ = eqv.symm ⟨u, hz'_ne_u.symm⟩, v₁ = eqv.symm ⟨v, hz'_ne_v.symm⟩
  let u₁ : Fin G₁.order := eqv.symm ⟨u, hz'_ne_u.symm⟩
  let v₁ : Fin G₁.order := eqv.symm ⟨v, hz'_ne_v.symm⟩
  have hfu₁ : fG u₁ = u := by rw [hfG_apply]; simp [u₁]
  have hfv₁ : fG v₁ = v := by rw [hfG_apply]; simp [v₁]
  have hf_ne_z : ∀ a : Fin G₁.order, f (fG a) ≠ z := fun a h =>
    (eqv a).2 (hpre_unique z (fG a) hz_ne_w h)
  let f₁ : Fin G₁.order → Fin S₁.order := fun a =>
    Classical.choose (show f (fG a) ∈ Set.range fS by rw [hrangeS]; exact hf_ne_z a)
  have hf₁ : ∀ a, fS (f₁ a) = f (fG a) := fun a =>
    Classical.choose_spec (show f (fG a) ∈ Set.range fS by rw [hrangeS]; exact hf_ne_z a)
  refine ⟨G₁, hsupG, u₁, v₁, ?_, f₁, ?_, ?_, ?_⟩
  · refine ⟨fun h => G.graph.ne_of_adj hadj (by rw [← hfu₁, ← hfv₁, h]), Or.inl ?_⟩
    rw [hfu₁, hfv₁]; exact hadj
  · intro a
    rcases hsurj (fS a) with ⟨p, hp⟩
    have hpz' : p ≠ z' := fun h => by
      have : fS a ∈ Set.range fS := ⟨a, rfl⟩
      rw [hrangeS] at this
      exact this (by rw [← hp, h, hpre z])
    refine ⟨eqv.symm ⟨p, hpz'⟩, fS.injective ?_⟩
    rw [hf₁, hfG_apply]; simp [hp]
  · intro a b
    rw [← fS.injective.eq_iff, hf₁, hf₁, hker]
    have h1 : fG a = fG b ↔ a = b := fG.injective.eq_iff
    have h2 : fG a = u ↔ a = u₁ := by rw [← hfu₁]; exact fG.injective.eq_iff
    have h3 : fG b = v ↔ b = v₁ := by rw [← hfv₁]; exact fG.injective.eq_iff
    have h4 : fG a = v ↔ a = v₁ := by rw [← hfv₁]; exact fG.injective.eq_iff
    have h5 : fG b = u ↔ b = u₁ := by rw [← hfu₁]; exact fG.injective.eq_iff
    rw [h1, h2, h3, h4, h5]
  · intro a b
    rw [hadjS]
    constructor
    · rintro ⟨hne, h1 | ⟨h2, h3⟩⟩
      · rcases (hmap (fS a) (fS b)).mp h1 with ⟨_, p, q, hp, hq, hpq⟩
        have hpz' : p ≠ z' := fun h => by
          have : fS a ∈ Set.range fS := ⟨a, rfl⟩
          rw [hrangeS] at this
          exact this (by rw [← hp, h, hpre z])
        have hqz' : q ≠ z' := fun h => by
          have : fS b ∈ Set.range fS := ⟨b, rfl⟩
          rw [hrangeS] at this
          exact this (by rw [← hq, h, hpre z])
        let p' : Fin G₁.order := eqv.symm ⟨p, hpz'⟩
        let q' : Fin G₁.order := eqv.symm ⟨q, hqz'⟩
        have hfp' : f₁ p' = a := fS.injective (by rw [hf₁, hfG_apply]; simp [p', hp])
        have hfq' : f₁ q' = b := fS.injective (by rw [hf₁, hfG_apply]; simp [q', hq])
        refine ⟨hne, p', q', hfp', hfq', fun h => hne (by rw [← hfp', ← hfq', h]), Or.inl ?_⟩
        rw [hfG_apply, hfG_apply]; simp [p', q', hpq]
      · rcases (hmap (fS a) z).mp h2 with ⟨_, p, pz, hp, hpz, hppz⟩
        rcases (hmap (fS b) z).mp h3 with ⟨_, q, qz, hq, hqz, hqqz⟩
        have hpz_eq : pz = z' := hpre_unique z pz hz_ne_w hpz
        have hqz_eq : qz = z' := hpre_unique z qz hz_ne_w hqz
        subst hpz_eq; subst hqz_eq
        have hpz' : p ≠ z' := G.graph.ne_of_adj hppz
        have hqz' : q ≠ z' := G.graph.ne_of_adj hqqz
        let p' : Fin G₁.order := eqv.symm ⟨p, hpz'⟩
        let q' : Fin G₁.order := eqv.symm ⟨q, hqz'⟩
        have hfp' : f₁ p' = a := fS.injective (by rw [hf₁, hfG_apply]; simp [p', hp])
        have hfq' : f₁ q' = b := fS.injective (by rw [hf₁, hfG_apply]; simp [q', hq])
        refine ⟨hne, p', q', hfp', hfq', fun h => hne (by rw [← hfp', ← hfq', h]), Or.inr ?_⟩
        rw [hfG_apply, hfG_apply]; simp [p', q', hppz, hqqz]
    · rintro ⟨hne, p', q', hp', hq', _, h1 | ⟨h2, h3⟩⟩
      · refine ⟨hne, Or.inl ?_⟩
        refine (hmap (fS a) (fS b)).mpr ⟨fun h => hne (fS.injective h), fG p', fG q', ?_, ?_, h1⟩
        · rw [← hf₁, hp']
        · rw [← hf₁, hq']
      · refine ⟨hne, Or.inr ⟨?_, ?_⟩⟩
        · refine (hmap (fS a) z).mpr ⟨fun h => ?_, fG p', z', ?_, hpre z, h2⟩
          · have : fS a ∈ Set.range fS := ⟨a, rfl⟩; rw [hrangeS] at this; exact this h
          · rw [← hf₁, hp']
        · refine (hmap (fS b) z).mpr ⟨fun h => ?_, fG q', z', ?_, hpre z, h3⟩
          · have : fS b ∈ Set.range fS := ⟨b, rfl⟩; rw [hrangeS] at this; exact this h
          · rw [← hf₁, hq']

set_option maxHeartbeats 800000 in
lemma exists_split_of_deg_ge_four (H : FiniteGraph) {u : Fin H.order} (hu : 4 ≤ degree H u) :
    ∃ G : FiniteGraph, Contraction G H ∧ ¬ IsInducedTopologicalMinor H G.graph := by
  -- Pick u₀ maximizing degree H
  have hne : (Finset.univ : Finset (Fin H.order)).Nonempty := ⟨u, Finset.mem_univ u⟩
  rcases Finset.exists_max_image Finset.univ (degree H) hne with ⟨u₀, _, hmax⟩
  have hd : 4 ≤ degree H u₀ := le_trans hu (hmax u (Finset.mem_univ u))
  let N := Finset.univ.filter (H.graph.Adj u₀)
  have hNcard : N.card = degree H u₀ := (degree_eq_card_neighborFinset H u₀).symm
  have hN2 : 2 ≤ N.card := by omega
  rcases Finset.exists_subset_card_eq hN2 with ⟨A, hAN, hAcard⟩
  -- Build G of order H.order + 1 by splitting u₀ into u₁ = castSucc u₀ (adj to A and u₂) and u₂ = last (adj to N \ A and u₁)
  let f : Fin (H.order + 1) → Fin H.order := fun x =>
    if hx : x.1 < H.order then ⟨x.1, hx⟩ else u₀
  let G : FiniteGraph :=
    { order := H.order + 1
      graph :=
        { Adj := fun x y =>
            (x = Fin.castSucc u₀ ∧ y = Fin.last H.order) ∨
            (x = Fin.last H.order ∧ y = Fin.castSucc u₀) ∨
            (x = Fin.castSucc u₀ ∧ y ≠ Fin.last H.order ∧ f y ∈ A) ∨
            (y = Fin.castSucc u₀ ∧ x ≠ Fin.last H.order ∧ f x ∈ A) ∨
            (x = Fin.last H.order ∧ y ≠ Fin.castSucc u₀ ∧ f y ∈ N \ A) ∨
            (y = Fin.last H.order ∧ x ≠ Fin.castSucc u₀ ∧ f x ∈ N \ A) ∨
            (x ≠ Fin.castSucc u₀ ∧ x ≠ Fin.last H.order ∧ y ≠ Fin.castSucc u₀ ∧ y ≠ Fin.last H.order ∧
              H.graph.Adj (f x) (f y))
          symm := ⟨fun x y h => by tauto⟩
          loopless := ⟨fun x h => by
            rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩ | ⟨_, _, _, _, h5⟩
            · exact Fin.castSucc_ne_last u₀ (h1.symm.trans h2)
            · exact Fin.castSucc_ne_last u₀ (h2.symm.trans h1)
            · have : f x = u₀ := by rw [h1]; simp [f]
              rw [this] at h3
              have hmem := hAN h3
              simp [N] at hmem
            · have : f x = u₀ := by rw [h1]; simp [f]
              rw [this] at h3
              have hmem := hAN h3
              simp [N] at hmem
            · have : f x = u₀ := by rw [h1]; simp [f]
              rw [this] at h3
              simp [N] at h3
            · have : f x = u₀ := by rw [h1]; simp [f]
              rw [this] at h3
              simp [N] at h3
            · exact H.graph.loopless.irrefl _ h5⟩ } }
  have hfc : ∀ a : Fin H.order, f (Fin.castSucc a) = a := fun a => by simp [f]
  have hfl : f (Fin.last H.order) = u₀ := by simp [f]
  have hContr : Contraction G H := by
    refine ⟨Fin.castSucc u₀, Fin.last H.order, Or.inl ⟨rfl, rfl⟩, f, ?_, ?_, ?_⟩
    · intro a; exact ⟨Fin.castSucc a, hfc a⟩
    · intro x y
      by_cases hx : x.1 < H.order <;> by_cases hy : y.1 < H.order
      · simp only [f, hx, hy, ↓reduceDIte]
        constructor
        · intro h; left; exact Fin.ext (congrArg (Fin.val : Fin H.order → ℕ) h)
        · rintro (rfl | ⟨_, h2⟩ | ⟨h1, _⟩)
          · rfl
          · exact (Nat.ne_of_lt hy (congrArg Fin.val h2)).elim
          · exact (Nat.ne_of_lt hx (congrArg Fin.val h1)).elim
      · have hy' : y = Fin.last H.order := Fin.ext (by
          have : y.1 < H.order + 1 := y.2; simp only [Fin.val_last]; omega)
        subst hy'
        rw [hfl]
        simp only [f, hx, ↓reduceDIte]
        constructor
        · intro h; right; left; exact ⟨Fin.ext (congrArg (Fin.val : Fin H.order → ℕ) h), trivial⟩
        · rintro (h | ⟨rfl, _⟩ | ⟨h1, _⟩)
          · exact (Nat.ne_of_lt hx (congrArg Fin.val h)).elim
          · rfl
          · exact (Nat.ne_of_lt hx (congrArg Fin.val h1)).elim
      · have hx' : x = Fin.last H.order := Fin.ext (by
          have : x.1 < H.order + 1 := x.2; simp only [Fin.val_last]; omega)
        subst hx'
        rw [hfl]
        simp only [f, hy, ↓reduceDIte]
        constructor
        · intro h; right; right; exact ⟨trivial, Fin.ext (congrArg (Fin.val : Fin H.order → ℕ) h.symm)⟩
        · rintro (h | ⟨_, h2⟩ | ⟨_, rfl⟩)
          · exact (Nat.ne_of_lt hy (congrArg Fin.val h.symm)).elim
          · exact (Nat.ne_of_lt hy (congrArg Fin.val h2)).elim
          · rfl
      · have hx' : x = Fin.last H.order := Fin.ext (by
          have : x.1 < H.order + 1 := x.2; simp only [Fin.val_last]; omega)
        have hy' : y = Fin.last H.order := Fin.ext (by
          have : y.1 < H.order + 1 := y.2; simp only [Fin.val_last]; omega)
        subst hx'; subst hy'; simp
    · intro a b
      constructor
      · intro hab
        refine ⟨H.graph.ne_of_adj hab, ?_⟩
        by_cases ha : a = u₀
        · subst a
          have hbN : b ∈ N := by simp [N, hab]
          by_cases hbA : b ∈ A
          · exact ⟨Fin.castSucc u₀, Fin.castSucc b, hfc u₀, hfc b,
              Or.inr (Or.inr (Or.inl ⟨rfl, Fin.castSucc_ne_last b, by rw [hfc]; exact hbA⟩))⟩
          · exact ⟨Fin.last H.order, Fin.castSucc b, hfl, hfc b,
              Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, fun h => H.graph.ne_of_adj hab (Fin.castSucc_injective _ h).symm,
                by rw [hfc]; exact Finset.mem_sdiff.mpr ⟨hbN, hbA⟩⟩))))⟩
        · by_cases hb : b = u₀
          · subst b
            have haN : a ∈ N := by simp [N, H.graph.adj_symm hab]
            by_cases haA : a ∈ A
            · exact ⟨Fin.castSucc a, Fin.castSucc u₀, hfc a, hfc u₀,
                Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Fin.castSucc_ne_last a, by rw [hfc]; exact haA⟩)))⟩
            · exact ⟨Fin.castSucc a, Fin.last H.order, hfc a, hfl,
                Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, fun h => ha (Fin.castSucc_injective _ h),
                  by rw [hfc]; exact Finset.mem_sdiff.mpr ⟨haN, haA⟩⟩)))))⟩
          · exact ⟨Fin.castSucc a, Fin.castSucc b, hfc a, hfc b,
              Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                ⟨fun h => ha (Fin.castSucc_injective _ h), Fin.castSucc_ne_last a,
                 fun h => hb (Fin.castSucc_injective _ h), Fin.castSucc_ne_last b,
                 by rw [hfc, hfc]; exact hab⟩)))))⟩
      · rintro ⟨hne, x, y, rfl, rfl, hxy⟩
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, _, h3⟩ | ⟨rfl, _, h3⟩ | ⟨rfl, _, h3⟩ | ⟨rfl, _, h3⟩ | ⟨_, _, _, _, h5⟩
        · exact (hne (by rw [hfc, hfl])).elim
        · exact (hne (by rw [hfc, hfl])).elim
        · rw [hfc]; have := hAN h3; simp [N] at this; exact this
        · rw [hfc]; have := hAN h3; simp [N] at this; exact H.graph.adj_symm this
        · rw [hfl]; have := (Finset.mem_sdiff.mp h3).1; simp [N] at this; exact this
        · rw [hfl]; have := (Finset.mem_sdiff.mp h3).1; simp [N] at this; exact H.graph.adj_symm this
        · exact h5
  -- Now compute degrees in G to show G has strictly fewer vertices of degree >= degree H u₀
  have hdeg_u₁ : degree G (Fin.castSucc u₀) = 3 := by
    rw [degree_eq_card_neighborFinset]
    trans (insert (Fin.last H.order) (A.image Fin.castSucc)).card
    · congr 1
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image]
      constructor
      · intro h
        rcases h with ⟨_, rfl⟩ | ⟨h1, _⟩ | ⟨_, h2, h3⟩ | ⟨_, _, h3⟩ | ⟨h1, _, _⟩ | ⟨_, h2, _⟩ | ⟨h1, _, _, _, _⟩
        · left; rfl
        · exact (Fin.castSucc_ne_last u₀ h1).elim
        · right
          have hlt : y.1 < H.order := by
            have : y.1 < H.order + 1 := y.2
            have : y.1 ≠ H.order := fun heq => h2 (Fin.ext heq)
            omega
          refine ⟨⟨y.1, hlt⟩, ?_, Fin.ext rfl⟩
          simpa [f, hlt] using h3
        · rw [hfc] at h3; have := hAN h3; simp [N] at this
        · exact (Fin.castSucc_ne_last u₀ h1).elim
        · exact (h2 rfl).elim
        · exact (h1 rfl).elim
      · rintro (rfl | ⟨a, ha, rfl⟩)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, Fin.castSucc_ne_last a, by rw [hfc]; exact ha⟩))
    · rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ (Fin.castSucc_injective _), hAcard]
      simp [Fin.castSucc_ne_last]
  have hdeg_u₂ : degree G (Fin.last H.order) = degree H u₀ - 1 := by
    rw [degree_eq_card_neighborFinset]
    trans (insert (Fin.castSucc u₀) ((N \ A).image Fin.castSucc)).card
    · congr 1
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image]
      constructor
      · intro h
        rcases h with ⟨h1, _⟩ | ⟨_, rfl⟩ | ⟨h1, _, _⟩ | ⟨_, h2, _⟩ | ⟨_, h2, h3⟩ | ⟨_, _, h3⟩ | ⟨_, h2, _, _, _⟩
        · exact (Fin.castSucc_ne_last u₀ h1.symm).elim
        · left; rfl
        · exact (Fin.castSucc_ne_last u₀ h1.symm).elim
        · exact (h2 rfl).elim
        · right
          have hlt : y.1 < H.order := by
            have hy : y ≠ Fin.last H.order := fun heq => by
              rw [heq, hfl] at h3; simp [N] at h3
            have : y.1 < H.order + 1 := y.2
            have : y.1 ≠ H.order := fun heq => hy (Fin.ext heq)
            omega
          refine ⟨⟨y.1, hlt⟩, ?_, Fin.ext rfl⟩
          simpa [f, hlt] using h3
        · rw [hfl] at h3; simp [N] at h3
        · exact (h2 rfl).elim
      · rintro (rfl | ⟨a, ha, rfl⟩)
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · have hau : a ≠ u₀ := fun h => by subst h; simp [N] at ha
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, fun h => hau (Fin.castSucc_injective _ h),
            by rw [hfc]; exact ha⟩))))
    · rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ (Fin.castSucc_injective _),
        Finset.card_sdiff_of_subset hAN, hNcard, hAcard]
      · omega
      · simp only [Finset.mem_image, not_exists, not_and]
        intro a ha heq
        have := Fin.castSucc_injective _ heq
        subst this; simp [N] at ha
  have hdeg_other : ∀ a : Fin H.order, a ≠ u₀ → degree G (Fin.castSucc a) = degree H a := by
    intro a ha
    rw [degree_eq_card_neighborFinset, degree_eq_card_neighborFinset]
    refine Finset.card_bij (fun y _ => f y) ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      rcases hy with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _, _⟩ | ⟨rfl, _, h3⟩ | ⟨h1, _, _⟩ | ⟨rfl, _, h3⟩ | ⟨_, _, _, _, h5⟩
      · exact (ha (Fin.castSucc_injective _ h1)).elim
      · exact (Fin.castSucc_ne_last a h1).elim
      · exact (ha (Fin.castSucc_injective _ h1)).elim
      · rw [hfc]; rw [hfc] at h3; have := hAN h3; simp [N] at this; exact H.graph.adj_symm this
      · exact (Fin.castSucc_ne_last a h1).elim
      · rw [hfl]; rw [hfc] at h3; have := (Finset.mem_sdiff.mp h3).1; simp [N] at this; exact H.graph.adj_symm this
      · rw [hfc] at h5; exact h5
    · intro y₁ hy₁ y₂ hy₂ hfy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂
      have hne_u₁ : Fin.castSucc a ≠ Fin.castSucc u₀ := fun h => ha (Fin.castSucc_injective _ h)
      have hne_u₂ : Fin.castSucc a ≠ Fin.last H.order := Fin.castSucc_ne_last a
      by_cases h1 : y₁ = Fin.castSucc u₀
      · by_cases h2 : y₂ = Fin.last H.order
        · exfalso
          subst h1; subst h2
          rcases hy₁ with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _, _⟩ | ⟨_, _, hA⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, _, h, _, _⟩
          · exact hne_u₁ h
          · exact hne_u₂ h
          · exact hne_u₁ h
          · rcases hy₂ with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, _, hNA⟩ | ⟨_, _, _, h, _⟩
            · exact hne_u₁ h
            · exact hne_u₂ h
            · exact hne_u₁ h
            · exact Fin.castSucc_ne_last u₀ h.symm
            · exact hne_u₂ h
            · exact (Finset.mem_sdiff.mp hNA).2 hA
            · exact h rfl
          · exact hne_u₂ h
          · exact Fin.castSucc_ne_last u₀ h
          · exact h rfl
        · by_cases h2' : y₂ = Fin.castSucc u₀
          · rw [h1, h2']
          · exfalso
            have hlt : y₂.1 < H.order := by
              have : y₂.1 < H.order + 1 := y₂.2
              have : y₂.1 ≠ H.order := fun heq => h2 (Fin.ext heq)
              omega
            rw [h1, hfc] at hfy
            have : y₂ = Fin.castSucc u₀ := Fin.ext (by
              have : (⟨y₂.1, hlt⟩ : Fin H.order) = u₀ := by simpa [f, hlt] using hfy.symm
              exact congrArg (Fin.val : Fin H.order → ℕ) this)
            exact h2' this
      · by_cases h1' : y₁ = Fin.last H.order
        · by_cases h2 : y₂ = Fin.castSucc u₀
          · exfalso
            subst h1'; subst h2
            rcases hy₂ with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _, _⟩ | ⟨_, _, hA⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, _, h, _, _⟩
            · exact hne_u₁ h
            · exact hne_u₂ h
            · exact hne_u₁ h
            · rcases hy₁ with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, _, hNA⟩ | ⟨_, _, _, h, _⟩
              · exact hne_u₁ h
              · exact hne_u₂ h
              · exact hne_u₁ h
              · exact Fin.castSucc_ne_last u₀ h.symm
              · exact hne_u₂ h
              · exact (Finset.mem_sdiff.mp hNA).2 hA
              · exact h rfl
            · exact hne_u₂ h
            · exact Fin.castSucc_ne_last u₀ h
            · exact h rfl
          · by_cases h2' : y₂ = Fin.last H.order
            · rw [h1', h2']
            · exfalso
              have hlt : y₂.1 < H.order := by
                have : y₂.1 < H.order + 1 := y₂.2
                have : y₂.1 ≠ H.order := fun heq => h2' (Fin.ext heq)
                omega
              rw [h1', hfl] at hfy
              have : y₂ = Fin.castSucc u₀ := Fin.ext (by
                have : (⟨y₂.1, hlt⟩ : Fin H.order) = u₀ := by simpa [f, hlt] using hfy.symm
                exact congrArg (Fin.val : Fin H.order → ℕ) this)
              exact h2 this
        · have hlt1 : y₁.1 < H.order := by
            have : y₁.1 < H.order + 1 := y₁.2
            have : y₁.1 ≠ H.order := fun heq => h1' (Fin.ext heq)
            omega
          have h2' : y₂ ≠ Fin.last H.order := fun h => by
            rw [h, hfl] at hfy
            have : y₁ = Fin.castSucc u₀ := Fin.ext (by
              have : (⟨y₁.1, hlt1⟩ : Fin H.order) = u₀ := by simpa [f, hlt1] using hfy
              exact congrArg (Fin.val : Fin H.order → ℕ) this)
            exact h1 this
          have hlt2 : y₂.1 < H.order := by
            have : y₂.1 < H.order + 1 := y₂.2
            have : y₂.1 ≠ H.order := fun heq => h2' (Fin.ext heq)
            omega
          simp only [f, hlt1, hlt2, ↓reduceDIte] at hfy
          exact Fin.ext (congrArg (Fin.val : Fin H.order → ℕ) hfy)
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      by_cases hbu : b = u₀
      · subst b
        by_cases haA : a ∈ A
        · refine ⟨Fin.castSucc u₀, ?_, hfc u₀⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Fin.castSucc_ne_last a, by rw [hfc]; exact haA⟩)))
        · refine ⟨Fin.last H.order, ?_, hfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, fun h => ha (Fin.castSucc_injective _ h),
            by rw [hfc]; exact Finset.mem_sdiff.mpr ⟨by simp [N, H.graph.adj_symm hb], haA⟩⟩)))))
      · refine ⟨Fin.castSucc b, ?_, hfc b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨fun h => ha (Fin.castSucc_injective _ h), Fin.castSucc_ne_last a,
           fun h => hbu (Fin.castSucc_injective _ h), Fin.castSucc_ne_last b,
           by rw [hfc, hfc]; exact hb⟩)))))
  -- Now prove ¬ IsInducedTopologicalMinor H G.graph by counting vertices of degree >= degree H u₀
  refine ⟨G, hContr, ?_⟩
  rintro ⟨S, hsub, ⟨emb⟩⟩
  rcases isSubdivision_exists_emb hsub with ⟨ι, hdegι, _⟩
  let d := degree H u₀
  let SH := Finset.univ.filter (fun v : Fin H.order => d ≤ degree H v)
  let SG := Finset.univ.filter (fun x : Fin G.order => d ≤ degree G x)
  have hle : SH.card ≤ SG.card := by
    refine Finset.card_le_card_of_injOn (fun v => emb (ι v)) ?_ ?_
    · intro v hv
      simp only [SH, SG, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      calc d ≤ degree H v := hv
        _ = degree S (ι v) := (hdegι v).symm
        _ ≤ degree G (emb (ι v)) := degree_le_of_embedding emb (ι v)
    · intro a _ b _ hab
      exact ι.injective (emb.injective hab)
  have hlt : SG.card < SH.card := by
    have hsubG : SG ⊆ (SH.erase u₀).image Fin.castSucc := by
      intro x hx
      simp only [SG, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hne_u₁ : x ≠ Fin.castSucc u₀ := fun h => by
        rw [h, hdeg_u₁] at hx; dsimp only [d] at hx; omega
      have hne_u₂ : x ≠ Fin.last H.order := fun h => by
        rw [h, hdeg_u₂] at hx; dsimp only [d] at hx; omega
      have hlt_x : x.1 < H.order := by
        have : x.1 < H.order + 1 := x.2
        have : x.1 ≠ H.order := fun heq => hne_u₂ (Fin.ext heq)
        omega
      let a : Fin H.order := ⟨x.1, hlt_x⟩
      have hx_eq : x = Fin.castSucc a := Fin.ext rfl
      have ha_ne : a ≠ u₀ := fun h => hne_u₁ (by rw [hx_eq, h])
      rw [hx_eq, hdeg_other a ha_ne] at hx
      exact Finset.mem_image.mpr ⟨a, Finset.mem_erase.mpr ⟨ha_ne, by simp [SH, hx]⟩, hx_eq.symm⟩
    have h1 : SG.card ≤ ((SH.erase u₀).image Fin.castSucc).card := Finset.card_le_card hsubG
    rw [Finset.card_image_of_injective _ (Fin.castSucc_injective _)] at h1
    have hu₀_mem : u₀ ∈ SH := by simp [SH, d]
    have h2 : (SH.erase u₀).card < SH.card := Finset.card_erase_lt_of_mem hu₀_mem
    omega
  omega

lemma conjunct1 (H : FiniteGraph) :
    HasUniversalImplication H ↔
      (∀ u, degree H u ≤ 3) ∧
      ∀ G S : FiniteGraph, G.order ≤ H.order + 4 → Contraction G S →
        IsSubdivision H S → IsInducedTopologicalMinor H G.graph := by
  constructor
  · intro hui
    refine ⟨?_, ?_⟩
    · intro u
      by_contra h
      have h4 : 4 ≤ degree H u := by omega
      rcases exists_split_of_deg_ge_four H h4 with ⟨G, hContr, hnot⟩
      exact hnot (hui G (Relation.ReflTransGen.head (Or.inl hContr) Relation.ReflTransGen.refl))
    · intro G S _ hContr hsub
      exact hui G (Relation.ReflTransGen.head (Or.inl hContr) (isSubdivision_to_isInducedMinor hsub))
  · rintro ⟨hdeg, hbound⟩
    -- Auxiliary claim by strong induction on S.order
    have hmain : ∀ n, ∀ G S : FiniteGraph, S.order = n → Contraction G S →
        IsSubdivision H S → IsInducedTopologicalMinor H G.graph := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro G S hn hContr hsub
        by_cases hle : G.order ≤ H.order + 4
        · exact hbound G S hle hContr hsub
        · rcases hContr with ⟨u, v, hc⟩
          have hGord : G.order = S.order + 1 := contractEdge_order hc
          have hSord : H.order + 4 ≤ S.order := by omega
          rcases hc with ⟨hadj, f, hsurj, hker, hmap⟩
          have hc' : ContractEdge G S u v := ⟨hadj, f, hsurj, hker, hmap⟩
          let w := f u
          by_cases hw2 : degree S w ≤ 2
          · rcases uncontract_deg_le_two hadj f hsurj hker hmap hw2 with hembS' | hsup
            · exact ⟨S, hsub, hembS'⟩
            · exact ⟨G, Relation.ReflTransGen.head (Or.inl hsup) hsub, ⟨SimpleGraph.Embedding.refl⟩⟩
          · -- degree S w = 3
            have hw3 : degree S w ≤ 3 := isSubdivision_max_deg (by omega) hsub hdeg w
            have hweq : degree S w = 3 := by omega
            rcases isSubdivision_exists_emb hsub with ⟨ι, hdegι, hsup⟩
            let NonOrig := Finset.univ.filter (fun z : Fin S.order => z ∉ Set.range ι)
            let NbrW := Finset.univ.filter (S.graph.Adj w)
            have hNonOrig_card : NonOrig.card = S.order - H.order := by
              have hcompl : NonOrig = Finset.univ \ (Finset.univ.image ι) := by
                ext z; simp [NonOrig]
              rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
                Fintype.card_fin, Finset.card_image_of_injective _ ι.injective, Finset.card_univ,
                Fintype.card_fin]
            have hNbrW_card : NbrW.card = 3 := by
              rw [← degree_eq_card_neighborFinset, hweq]
            have hdiff : (NonOrig \ NbrW).Nonempty := by
              rw [Finset.nonempty_iff_ne_empty]
              intro hemp
              have hsub1 : NonOrig ⊆ NbrW := Finset.sdiff_eq_empty_iff_subset.mp hemp
              have := Finset.card_le_card hsub1
              omega
            rcases hdiff with ⟨z, hz⟩
            have hz_not_orig : z ∉ Set.range ι :=
              (Finset.mem_filter.mp (Finset.mem_sdiff.mp hz).1).2
            have hz_not_nbr : ¬ S.graph.Adj w z := by
              have := (Finset.mem_sdiff.mp hz).2; simp [NbrW] at this; exact this
            rcases hsup z hz_not_orig with ⟨hdegz, S₁, fS, hsS, hsub₁⟩
            have hz_ne_w : z ≠ w := fun h => by rw [h] at hdegz; omega
            rcases lift_suppression_across_contraction hadj f hsurj hker hmap hsS hz_ne_w
                (fun h => hz_not_nbr (S.graph.adj_symm h)) with ⟨G₁, hsupG, hContr₁⟩
            have hS₁ord : S₁.order < n := by
              have := suppressionAt_order hsS
              omega
            exact isInducedTopologicalMinor_of_suppression hsupG (ih S₁.order hS₁ord G₁ S₁ rfl hContr₁ hsub₁)
    intro G hminor
    induction hminor using Relation.ReflTransGen.head_induction_on with
    | refl => exact isInducedTopologicalMinor_refl H
    | @head G₀ G₁ hstep _ ih =>
      rcases hstep with ⟨u, v, hc⟩ | hemb
      · rcases ih with ⟨S, hsub, ⟨embS⟩⟩
        rcases pullback_contraction hc embS with hembG | ⟨G', ⟨embG'⟩, u', v', hc'⟩
        · exact ⟨S, hsub, hembG⟩
        · exact isInducedTopologicalMinor_of_embedding (hmain S.order G' S rfl ⟨u', v', hc'⟩ hsub) embG'
      · obtain ⟨emb⟩ := hemb
        exact isInducedTopologicalMinor_of_embedding ih emb

/-! ### Conjunct 3: degree 3 vertex lies in a triangle -/

def HasClaw {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ c v₁ v₂ v₃ : V,
    G.Adj c v₁ ∧ G.Adj c v₂ ∧ G.Adj c v₃ ∧
    v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧
    ¬ G.Adj v₁ v₂ ∧ ¬ G.Adj v₁ v₃ ∧ ¬ G.Adj v₂ v₃

lemma hasClaw_of_embedding {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (h : HasClaw G) (e : G ↪g H) : HasClaw H := by
  rcases h with ⟨c, v₁, v₂, v₃, h1, h2, h3, hn12, hn13, hn23, na12, na13, na23⟩
  exact ⟨e c, e v₁, e v₂, e v₃,
    e.map_rel_iff.mpr h1, e.map_rel_iff.mpr h2, e.map_rel_iff.mpr h3,
    fun h => hn12 (e.injective h), fun h => hn13 (e.injective h), fun h => hn23 (e.injective h),
    fun h => na12 (e.map_rel_iff.mp h), fun h => na13 (e.map_rel_iff.mp h), fun h => na23 (e.map_rel_iff.mp h)⟩

lemma lineGraph_no_claw {V : Type*} (G : SimpleGraph V) : ¬ HasClaw G.lineGraph := by
  rintro ⟨c, v₁, v₂, v₃, h1, h2, h3, hn12, hn13, hn23, na12, na13, na23⟩
  rcases c with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ a b =>
    rw [SimpleGraph.lineGraph_adj_iff_exists] at h1 h2 h3
    rcases h1.2 with ⟨x₁, hx₁c, hx₁⟩
    rcases h2.2 with ⟨x₂, hx₂c, hx₂⟩
    rcases h3.2 with ⟨x₃, hx₃c, hx₃⟩
    simp only [Sym2.mem_iff] at hx₁c hx₂c hx₃c
    rcases hx₁c with h1a | h1b <;> rcases hx₂c with h2a | h2b <;> rcases hx₃c with h3a | h3b
    · exact na12 ((SimpleGraph.lineGraph_adj_iff_exists).mpr ⟨hn12, a, h1a ▸ hx₁, h2a ▸ hx₂⟩)
    · exact na12 ((SimpleGraph.lineGraph_adj_iff_exists).mpr ⟨hn12, a, h1a ▸ hx₁, h2a ▸ hx₂⟩)
    · exact na13 ((SimpleGraph.lineGraph_adj_iff_exists).mpr ⟨hn13, a, h1a ▸ hx₁, h3a ▸ hx₃⟩)
    · exact na23 ((SimpleGraph.lineGraph_adj_iff_exists).mpr ⟨hn23, b, h2b ▸ hx₂, h3b ▸ hx₃⟩)
    · exact na23 ((SimpleGraph.lineGraph_adj_iff_exists).mpr ⟨hn23, a, h2a ▸ hx₂, h3a ▸ hx₃⟩)
    · exact na13 ((SimpleGraph.lineGraph_adj_iff_exists).mpr ⟨hn13, b, h1b ▸ hx₁, h3b ▸ hx₃⟩)
    · exact na12 ((SimpleGraph.lineGraph_adj_iff_exists).mpr ⟨hn12, b, h1b ▸ hx₁, h2b ▸ hx₂⟩)
    · exact na12 ((SimpleGraph.lineGraph_adj_iff_exists).mpr ⟨hn12, b, h1b ▸ hx₁, h2b ▸ hx₂⟩)

lemma hasClaw_of_suppression {G H : FiniteGraph} (hs : Suppression G H) (h : HasClaw H.graph) :
    HasClaw G.graph := by
  rcases hs with ⟨z, x, y, hxy, hna, hz, f, hrange, hadj⟩
  rcases h with ⟨c, v₁, v₂, v₃, h1, h2, h3, hn12, hn13, hn23, na12, na13, na23⟩
  have hnaG : ∀ a b, a ≠ b → ¬ H.graph.Adj a b → ¬ G.graph.Adj (f a) (f b) := fun a b hab hnaH hG =>
    hnaH ((hadj a b).mpr ⟨hab, Or.inl hG⟩)
  have hna12 : ¬ G.graph.Adj (f v₁) (f v₂) := hnaG v₁ v₂ hn12 na12
  have hna13 : ¬ G.graph.Adj (f v₁) (f v₃) := hnaG v₁ v₃ hn13 na13
  have hna23 : ¬ G.graph.Adj (f v₂) (f v₃) := hnaG v₂ v₃ hn23 na23
  have hfc_ne_z : f c ≠ z := by have : f c ∈ Set.range f := ⟨c, rfl⟩; rw [hrange] at this; exact this
  have hfv₁_ne_z : f v₁ ≠ z := by have : f v₁ ∈ Set.range f := ⟨v₁, rfl⟩; rw [hrange] at this; exact this
  have hfv₂_ne_z : f v₂ ≠ z := by have : f v₂ ∈ Set.range f := ⟨v₂, rfl⟩; rw [hrange] at this; exact this
  have hfv₃_ne_z : f v₃ ≠ z := by have : f v₃ ∈ Set.range f := ⟨v₃, rfl⟩; rw [hrange] at this; exact this
  have hc1 := ((hadj c v₁).mp h1).2
  have hc2 := ((hadj c v₂).mp h2).2
  have hc3 := ((hadj c v₃).mp h3).2
  have huniq_z : ∀ a, G.graph.Adj (f c) z → G.graph.Adj (f a) z → a ≠ c →
      ∀ b, b ≠ a → b ≠ c → ¬ G.graph.Adj (f b) z := by
    intro a hcz haz hac b hba hbc hbz
    rcases (hz (f c)).mp (G.graph.adj_symm hcz) with hfc | hfc <;>
    rcases (hz (f a)).mp (G.graph.adj_symm haz) with hfa | hfa <;>
    rcases (hz (f b)).mp (G.graph.adj_symm hbz) with hfb | hfb
    · exact hac (f.injective (hfa.trans hfc.symm))
    · exact hac (f.injective (hfa.trans hfc.symm))
    · exact hbc (f.injective (hfb.trans hfc.symm))
    · exact hba (f.injective (hfb.trans hfa.symm))
    · exact hba (f.injective (hfb.trans hfa.symm))
    · exact hbc (f.injective (hfb.trans hfc.symm))
    · exact hac (f.injective (hfa.trans hfc.symm))
    · exact hac (f.injective (hfa.trans hfc.symm))
  rcases hc1 with hG1 | ⟨hcz, hv1z⟩
  · rcases hc2 with hG2 | ⟨hcz, hv2z⟩
    · rcases hc3 with hG3 | ⟨hcz, hv3z⟩
      · exact ⟨f c, f v₁, f v₂, f v₃, hG1, hG2, hG3,
          fun h => hn12 (f.injective h), fun h => hn13 (f.injective h), fun h => hn23 (f.injective h),
          hna12, hna13, hna23⟩
      · have hnz1 : ¬ G.graph.Adj (f v₁) z :=
          huniq_z v₃ hcz hv3z (H.graph.ne_of_adj h3).symm v₁ hn13 (H.graph.ne_of_adj h1).symm
        have hnz2 : ¬ G.graph.Adj (f v₂) z :=
          huniq_z v₃ hcz hv3z (H.graph.ne_of_adj h3).symm v₂ hn23 (H.graph.ne_of_adj h2).symm
        exact ⟨f c, f v₁, f v₂, z, hG1, hG2, hcz,
          fun h => hn12 (f.injective h), hfv₁_ne_z, hfv₂_ne_z, hna12, hnz1, hnz2⟩
    · have hnz1 : ¬ G.graph.Adj (f v₁) z :=
        huniq_z v₂ hcz hv2z (H.graph.ne_of_adj h2).symm v₁ hn12 (H.graph.ne_of_adj h1).symm
      have hnz3 : ¬ G.graph.Adj (f v₃) z :=
        huniq_z v₂ hcz hv2z (H.graph.ne_of_adj h2).symm v₃ hn23.symm (H.graph.ne_of_adj h3).symm
      have hG3 : G.graph.Adj (f c) (f v₃) := by
        rcases hc3 with h | ⟨_, h⟩
        · exact h
        · exact (hnz3 h).elim
      exact ⟨f c, f v₁, z, f v₃, hG1, hcz, hG3,
        hfv₁_ne_z, fun h => hn13 (f.injective h), hfv₃_ne_z.symm,
        hnz1, hna13, fun h => hnz3 (G.graph.adj_symm h)⟩
  · have hnz2 : ¬ G.graph.Adj (f v₂) z :=
      huniq_z v₁ hcz hv1z (H.graph.ne_of_adj h1).symm v₂ hn12.symm (H.graph.ne_of_adj h2).symm
    have hnz3 : ¬ G.graph.Adj (f v₃) z :=
      huniq_z v₁ hcz hv1z (H.graph.ne_of_adj h1).symm v₃ hn13.symm (H.graph.ne_of_adj h3).symm
    have hG2 : G.graph.Adj (f c) (f v₂) := by
      rcases hc2 with h | ⟨_, h⟩
      · exact h
      · exact (hnz2 h).elim
    have hG3 : G.graph.Adj (f c) (f v₃) := by
      rcases hc3 with h | ⟨_, h⟩
      · exact h
      · exact (hnz3 h).elim
    exact ⟨f c, z, f v₂, f v₃, hcz, hG2, hG3,
      hfv₂_ne_z.symm, hfv₃_ne_z.symm, fun h => hn23 (f.injective h),
      fun h => hnz2 (G.graph.adj_symm h), fun h => hnz3 (G.graph.adj_symm h), hna23⟩

lemma hasClaw_of_isSubdivision {H S : FiniteGraph} (hsub : IsSubdivision H S) (h : HasClaw H.graph) :
    HasClaw S.graph := by
  induction hsub using Relation.ReflTransGen.head_induction_on with
  | refl => exact h
  | @head G₁ G₂ hstep _ ih =>
    rcases hstep with hs | he
    · exact hasClaw_of_suppression hs ih
    · obtain ⟨e⟩ := he
      exact hasClaw_of_embedding ih e.symm.toEmbedding

lemma isInducedMinor_of_clique_quotient (G H : FiniteGraph)
    (π : Fin G.order → Fin H.order) (hsurj : Function.Surjective π)
    (hclique : ∀ x y, x ≠ y → π x = π y → G.graph.Adj x y)
    (hmap : ∀ a b, H.graph.Adj a b ↔ a ≠ b ∧ ∃ x y, π x = a ∧ π y = b ∧ G.graph.Adj x y) :
    IsInducedMinor H G := by
  have hmain : ∀ n, ∀ G : FiniteGraph, G.order = n →
      ∀ π : Fin G.order → Fin H.order, Function.Surjective π →
      (∀ x y, x ≠ y → π x = π y → G.graph.Adj x y) →
      (∀ a b, H.graph.Adj a b ↔ a ≠ b ∧ ∃ x y, π x = a ∧ π y = b ∧ G.graph.Adj x y) →
      IsInducedMinor H G := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro G hn π hsurj hclique hmap
      by_cases hinj : Function.Injective π
      · let eqv : Fin G.order ≃ Fin H.order := Equiv.ofBijective π ⟨hinj, hsurj⟩
        have hiso : H.graph ≃g G.graph :=
          { toEquiv := eqv.symm
            map_rel_iff' := by
              intro a b
              rw [hmap]
              constructor
              · intro hab
                refine ⟨fun h => G.graph.ne_of_adj hab (by rw [h]), eqv.symm a, eqv.symm b,
                  eqv.apply_symm_apply a, eqv.apply_symm_apply b, hab⟩
              · rintro ⟨_, x, y, hx, hy, hxy⟩
                have hx' : x = eqv.symm a := eqv.injective (hx.trans (eqv.apply_symm_apply a).symm)
                have hy' : y = eqv.symm b := eqv.injective (hy.trans (eqv.apply_symm_apply b).symm)
                rwa [← hx', ← hy'] }
        exact Relation.ReflTransGen.head (Or.inr ⟨hiso.toEmbedding⟩) Relation.ReflTransGen.refl
      · unfold Function.Injective at hinj
        push_neg at hinj
        rcases hinj with ⟨u, v, hπuv, huv⟩
        have hadj : G.graph.Adj u v := hclique u v huv hπuv
        let G' := contractGraph G u v hadj
        have hc : ContractEdge G G' u v := contractEdge_contractGraph G u v hadj
        have hord : G'.order < n := by
          have := contractEdge_order hc
          omega
        rcases hc with ⟨_, f, hfsurj, hfker, hfmap⟩
        let π' : Fin G'.order → Fin H.order := fun a => π (Classical.choose (hfsurj a))
        have hπ'_f : ∀ x, π' (f x) = π x := fun x => by
          have hspec : f (Classical.choose (hfsurj (f x))) = f x := Classical.choose_spec (hfsurj (f x))
          rcases (hfker _ x).mp hspec with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · dsimp only [π']; rw [h]
          · dsimp only [π']; rw [h1, h2, hπuv]
          · dsimp only [π']; rw [h1, h2, ← hπuv]
        have hminor' : IsInducedMinor H G' := by
          refine ih G'.order hord G' rfl π' ?_ ?_ ?_
          · intro b
            rcases hsurj b with ⟨x, rfl⟩
            exact ⟨f x, hπ'_f x⟩
          · intro a b hab hπab
            rcases hfsurj a with ⟨x, rfl⟩
            rcases hfsurj b with ⟨y, rfl⟩
            rw [hπ'_f, hπ'_f] at hπab
            have hxy : x ≠ y := fun h => hab (by rw [h])
            exact (hfmap (f x) (f y)).mpr ⟨hab, x, y, rfl, rfl, hclique x y hxy hπab⟩
          · intro a b
            rw [hmap]
            constructor
            · rintro ⟨hab, x, y, hx, hy, hxy⟩
              refine ⟨hab, f x, f y, by rw [hπ'_f, hx], by rw [hπ'_f, hy], ?_⟩
              refine (hfmap (f x) (f y)).mpr ⟨fun h => hab (by rw [← hx, ← hy, ← hπ'_f x, ← hπ'_f y, h]),
                x, y, rfl, rfl, hxy⟩
            · rintro ⟨hab, p, q, hp, hq, hpq⟩
              rcases (hfmap p q).mp hpq with ⟨_, x, y, rfl, rfl, hxy⟩
              exact ⟨hab, x, y, by rw [← hπ'_f, hp], by rw [← hπ'_f, hq], hxy⟩
        exact Relation.ReflTransGen.head (Or.inl ⟨u, v, contractEdge_contractGraph G u v hadj⟩) hminor'
  exact hmain G.order G rfl π hsurj hclique hmap

lemma conjunct3 (H : FiniteGraph) (hui : HasUniversalImplication H) :
    ∀ u, degree H u = 3 → ∃ v w, H.graph.Adj u v ∧ H.graph.Adj u w ∧ H.graph.Adj v w := by
  intro u hdeg
  by_contra hnotri
  push_neg at hnotri
  -- u and its 3 neighbors form a claw in H!
  have hclawH : HasClaw H.graph := by
    have hcard : (Finset.univ.filter (H.graph.Adj u)).card = 3 := by
      rw [← degree_eq_card_neighborFinset, hdeg]
    rw [Finset.card_eq_three] at hcard
    rcases hcard with ⟨v₁, v₂, v₃, hn12, hn13, hn23, hset⟩
    have hv₁ : H.graph.Adj u v₁ := by
      have : v₁ ∈ Finset.univ.filter (H.graph.Adj u) := by rw [hset]; simp
      exact (Finset.mem_filter.mp this).2
    have hv₂ : H.graph.Adj u v₂ := by
      have : v₂ ∈ Finset.univ.filter (H.graph.Adj u) := by rw [hset]; simp
      exact (Finset.mem_filter.mp this).2
    have hv₃ : H.graph.Adj u v₃ := by
      have : v₃ ∈ Finset.univ.filter (H.graph.Adj u) := by rw [hset]; simp
      exact (Finset.mem_filter.mp this).2
    exact ⟨u, v₁, v₂, v₃, hv₁, hv₂, hv₃, hn12, hn13, hn23,
      hnotri v₁ v₂ hv₁ hv₂, hnotri v₁ v₃ hv₁ hv₃, hnotri v₂ v₃ hv₂ hv₃⟩
  -- Build G = (oneSubdivision H).lineGraph ⊕ isolated vertices for deg-0 vertices of H
  let V := (oneSubdivision H).edgeSet ⊕ {v : Fin H.order // degree H v = 0}
  let G_raw : SimpleGraph V :=
    { Adj := fun x y => match x, y with
        | Sum.inl e₁, Sum.inl e₂ => (oneSubdivision H).lineGraph.Adj e₁ e₂
        | _, _ => False
      symm := ⟨fun x y h => by
        cases x <;> cases y <;> simp_all [(oneSubdivision H).lineGraph.adj_symm]⟩
      loopless := ⟨fun x h => by
        cases x <;> simp_all⟩ }
  let G := toFiniteGraph G_raw
  let isoG := toFiniteGraphIso G_raw
  -- G is claw-free
  have hnoclawG : ¬ HasClaw G.graph := by
    intro hc
    have hc_raw : HasClaw G_raw := hasClaw_of_embedding hc isoG.toEmbedding
    rcases hc_raw with ⟨c, v₁, v₂, v₃, h1, h2, h3, hn12, hn13, hn23, na12, na13, na23⟩
    cases c with
    | inr _ => exact h1
    | inl c =>
      cases v₁ with
      | inr _ => exact h1
      | inl v₁ =>
        cases v₂ with
        | inr _ => exact h2
        | inl v₂ =>
          cases v₃ with
          | inr _ => exact h3
          | inl v₃ =>
            exact lineGraph_no_claw (oneSubdivision H)
              ⟨c, v₁, v₂, v₃, h1, h2, h3,
                fun h => hn12 (by rw [h]), fun h => hn13 (by rw [h]), fun h => hn23 (by rw [h]),
                na12, na13, na23⟩
  -- Every edge of oneSubdivision H has a unique Sum.inl vertex
  have hedge_decomp : ∀ e : (oneSubdivision H).edgeSet,
      ∃ (v : Fin H.order) (eH : H.graph.edgeSet),
        e.1 = s(Sum.inl v, Sum.inr eH) ∧ v ∈ (eH : Sym2 (Fin H.order)) := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
      cases a with
      | inl v =>
        cases b with
        | inl _ => exact he.elim
        | inr eH => exact ⟨v, eH, rfl, he⟩
      | inr eH =>
        cases b with
        | inl v => exact ⟨v, eH, Sym2.eq_swap, he⟩
        | inr _ => exact he.elim
  let π_raw : V → Fin H.order := fun x =>
    match x with
    | Sum.inl e => Classical.choose (hedge_decomp e)
    | Sum.inr ⟨v, _⟩ => v
  have hπ_raw_inl : ∀ e : (oneSubdivision H).edgeSet,
      ∃ eH : H.graph.edgeSet, e.1 = s(Sum.inl (π_raw (Sum.inl e)), Sum.inr eH) ∧
        π_raw (Sum.inl e) ∈ (eH : Sym2 (Fin H.order)) := fun e =>
    Classical.choose_spec (hedge_decomp e)
  have hminor : IsInducedMinor H G := by
    refine isInducedMinor_of_clique_quotient G H (fun x => π_raw (isoG x)) ?_ ?_ ?_
    · intro v
      by_cases hv : degree H v = 0
      · exact ⟨isoG.symm (Sum.inr ⟨v, hv⟩), by simp [π_raw]⟩
      · have hne : (Finset.univ.filter (H.graph.Adj v)).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp
          apply hv
          rw [degree_eq_card_neighborFinset, hemp, Finset.card_empty]
        rcases hne with ⟨w, hw⟩
        have hvw : H.graph.Adj v w := (Finset.mem_filter.mp hw).2
        let eH : H.graph.edgeSet := ⟨s(v, w), hvw⟩
        let e1 : (oneSubdivision H).edgeSet := ⟨s(Sum.inl v, Sum.inr eH), by
          show incidenceAdj H (Sum.inl v) (Sum.inr eH)
          simp [incidenceAdj, eH]⟩
        refine ⟨isoG.symm (Sum.inl e1), ?_⟩
        dsimp only
        rw [RelIso.apply_symm_apply]
        rcases hπ_raw_inl e1 with ⟨eH', he1', _⟩
        have hmem : Sum.inl (π_raw (Sum.inl e1)) ∈ (e1.1 : Sym2 _) := by rw [he1']; simp
        simp only [e1, Sym2.mem_iff, Sum.inl.injEq, reduceCtorEq, or_false] at hmem
        exact hmem
    · intro x y hxy hπ
      rw [← isoG.map_rel_iff]
      cases hx : isoG x with
      | inr p =>
        cases hy : isoG y with
        | inr q =>
          exfalso
          rw [hx, hy] at hπ
          have : p = q := Subtype.ext hπ
          exact hxy (isoG.injective (by rw [hx, hy, this]))
        | inl e₂ =>
          exfalso
          rw [hx, hy] at hπ
          rcases hπ_raw_inl e₂ with ⟨eH, _, hmem⟩
          rw [← hπ] at hmem
          rcases eH with ⟨eH_val, heH⟩
          induction eH_val using Sym2.ind with
          | _ a b =>
            simp only [Sym2.mem_iff] at hmem
            have hadj_p : ∃ w, H.graph.Adj p.1 w := by
              rcases hmem with rfl | rfl
              · exact ⟨b, heH⟩
              · exact ⟨a, H.graph.adj_symm heH⟩
            rcases hadj_p with ⟨w, hw⟩
            have hpos : 0 < degree H p.1 := by
              rw [degree_eq_card_neighborFinset]
              exact Finset.card_pos.mpr ⟨w, by simp [hw]⟩
            have := p.2
            omega
      | inl e₁ =>
        cases hy : isoG y with
        | inr q =>
          exfalso
          rw [hx, hy] at hπ
          rcases hπ_raw_inl e₁ with ⟨eH, _, hmem⟩
          rw [hπ] at hmem
          rcases eH with ⟨eH_val, heH⟩
          induction eH_val using Sym2.ind with
          | _ a b =>
            simp only [Sym2.mem_iff] at hmem
            have hadj_q : ∃ w, H.graph.Adj q.1 w := by
              rcases hmem with rfl | rfl
              · exact ⟨b, heH⟩
              · exact ⟨a, H.graph.adj_symm heH⟩
            rcases hadj_q with ⟨w, hw⟩
            have hpos : 0 < degree H q.1 := by
              rw [degree_eq_card_neighborFinset]
              exact Finset.card_pos.mpr ⟨w, by simp [hw]⟩
            have := q.2
            omega
        | inl e₂ =>
          rw [hx, hy] at hπ
          show (oneSubdivision H).lineGraph.Adj e₁ e₂
          rw [SimpleGraph.lineGraph_adj_iff_exists]
          refine ⟨fun h => hxy (isoG.injective (by rw [hx, hy, h])), Sum.inl (π_raw (Sum.inl e₁)), ?_, ?_⟩
          · rcases hπ_raw_inl e₁ with ⟨eH₁, he₁, _⟩
            rw [he₁]; simp
          · rcases hπ_raw_inl e₂ with ⟨eH₂, he₂, _⟩
            rw [he₂, ← hπ]; simp
    · intro a b
      constructor
      · intro hab
        refine ⟨H.graph.ne_of_adj hab, ?_⟩
        let eH : H.graph.edgeSet := ⟨s(a, b), hab⟩
        let e₁ : (oneSubdivision H).edgeSet := ⟨s(Sum.inl a, Sum.inr eH), by
          show incidenceAdj H (Sum.inl a) (Sum.inr eH); simp [incidenceAdj, eH]⟩
        let e₂ : (oneSubdivision H).edgeSet := ⟨s(Sum.inl b, Sum.inr eH), by
          show incidenceAdj H (Sum.inl b) (Sum.inr eH); simp [incidenceAdj, eH]⟩
        have hπ₁ : π_raw (Sum.inl e₁) = a := by
          rcases hπ_raw_inl e₁ with ⟨_, he₁, _⟩
          have hm : Sum.inl (π_raw (Sum.inl e₁)) ∈ (e₁.1 : Sym2 _) := by rw [he₁]; simp
          simpa [e₁, Sym2.mem_iff] using hm
        have hπ₂ : π_raw (Sum.inl e₂) = b := by
          rcases hπ_raw_inl e₂ with ⟨_, he₂, _⟩
          have hm : Sum.inl (π_raw (Sum.inl e₂)) ∈ (e₂.1 : Sym2 _) := by rw [he₂]; simp
          simpa [e₂, Sym2.mem_iff] using hm
        refine ⟨isoG.symm (Sum.inl e₁), isoG.symm (Sum.inl e₂), by simp [hπ₁], by simp [hπ₂], ?_⟩
        rw [← isoG.map_rel_iff, RelIso.apply_symm_apply, RelIso.apply_symm_apply]
        show (oneSubdivision H).lineGraph.Adj e₁ e₂
        rw [SimpleGraph.lineGraph_adj_iff_exists]
        refine ⟨fun h => H.graph.ne_of_adj hab (by
          have h1 : Sum.inl a ∈ (e₂.1 : Sym2 _) := by rw [← h]; simp [e₁]
          simpa [e₂, Sym2.mem_iff] using h1), Sum.inr eH, by simp [e₁], by simp [e₂]⟩
      · rintro ⟨hab, x, y, hx, hy, hxy⟩
        have hxy_raw : G_raw.Adj (isoG x) (isoG y) := isoG.map_rel_iff.mpr hxy
        cases hgx : isoG x with
        | inr _ => rw [hgx] at hxy_raw; exact hxy_raw.elim
        | inl e₁ =>
          cases hgy : isoG y with
          | inr _ => rw [hgx, hgy] at hxy_raw; exact hxy_raw.elim
          | inl e₂ =>
            rw [hgx] at hx; rw [hgy] at hy
            rw [hgx, hgy] at hxy_raw
            rcases (SimpleGraph.lineGraph_adj_iff_exists).mp hxy_raw with ⟨_, w, hw₁, hw₂⟩
            rcases hπ_raw_inl e₁ with ⟨eH₁, he₁, hma⟩
            rcases hπ_raw_inl e₂ with ⟨eH₂, he₂, hmb⟩
            rw [hx] at he₁ hma; rw [hy] at he₂ hmb
            rw [he₁, Sym2.mem_iff] at hw₁
            rw [he₂, Sym2.mem_iff] at hw₂
            rcases hw₁ with rfl | rfl <;> rcases hw₂ with h | h
            · exact (hab (Sum.inl.inj h)).elim
            · exact (Sum.inl_ne_inr h).elim
            · exact (Sum.inr_ne_inl h).elim
            · have heq : eH₁ = eH₂ := Sum.inr.inj h
              subst heq
              rcases eH₁ with ⟨eH_val, heH⟩
              induction eH_val using Sym2.ind with
              | _ p q =>
                simp only [Sym2.mem_iff] at hma hmb
                rcases hma with rfl | rfl <;> rcases hmb with rfl | rfl
                · exact (hab rfl).elim
                · exact heH
                · exact H.graph.adj_symm heH
                · exact (hab rfl).elim
  rcases hui G hminor with ⟨S, hsub, ⟨emb⟩⟩
  exact hnoclawG (hasClaw_of_embedding (hasClaw_of_isSubdivision hsub hclawH) emb)

/-! ### Conjunct 4: Line graph of oneSubdivision characterization -/

lemma degreeTwoContraction_to_lineGraph_suppression_at {F₁ F₂ : FiniteGraph}
    {u v : Fin F₁.order} (hc : ContractEdge F₁ F₂ u v)
    (hdu : degree F₁ u = 2) (hdv : degree F₁ v = 2)
    (hnoc : ¬ ∃ w, F₁.graph.Adj u w ∧ F₁.graph.Adj v w) :
    ∃ (f : Fin (toFiniteGraph F₂.graph.lineGraph).order ↪ Fin (toFiniteGraph F₁.graph.lineGraph).order),
      SuppressionAt (toFiniteGraph F₁.graph.lineGraph) (toFiniteGraph F₂.graph.lineGraph)
        ((toFiniteGraphIso F₁.graph.lineGraph).symm ⟨s(u, v), hc.1⟩) f := by
  rcases hc with ⟨hadj, f, hsurj, hker, hmap⟩
  have huv : u ≠ v := F₁.graph.ne_of_adj hadj
  have hfu : f u = f v := (hker u v).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  -- Find unique other neighbor x of u and y of v
  have hNu : (Finset.univ.filter (F₁.graph.Adj u)).card = 2 := by
    rw [← degree_eq_card_neighborFinset, hdu]
  have hNv : (Finset.univ.filter (F₁.graph.Adj v)).card = 2 := by
    rw [← degree_eq_card_neighborFinset, hdv]
  rw [Finset.card_eq_two] at hNu hNv
  have hex_x : ∃ x, x ≠ v ∧ ∀ w, F₁.graph.Adj u w ↔ w = v ∨ w = x := by
    rcases hNu with ⟨a, b, hab, hset⟩
    have hv_mem : v ∈ ({a, b} : Finset (Fin F₁.order)) := by rw [← hset]; simp [hadj]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv_mem
    rcases hv_mem with rfl | rfl
    · refine ⟨b, hab.symm, fun w => ?_⟩
      have : w ∈ Finset.univ.filter (F₁.graph.Adj u) ↔ w ∈ ({v, b} : Finset _) := by rw [hset]
      simpa using this
    · refine ⟨a, hab, fun w => ?_⟩
      have : w ∈ Finset.univ.filter (F₁.graph.Adj u) ↔ w ∈ ({a, v} : Finset _) := by rw [hset]
      simpa [or_comm] using this
  have hex_y : ∃ y, y ≠ u ∧ ∀ w, F₁.graph.Adj v w ↔ w = u ∨ w = y := by
    rcases hNv with ⟨a, b, hab, hset⟩
    have hu_mem : u ∈ ({a, b} : Finset (Fin F₁.order)) := by rw [← hset]; simp [F₁.graph.adj_symm hadj]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem
    rcases hu_mem with rfl | rfl
    · refine ⟨b, hab.symm, fun w => ?_⟩
      have : w ∈ Finset.univ.filter (F₁.graph.Adj v) ↔ w ∈ ({u, b} : Finset _) := by rw [hset]
      simpa using this
    · refine ⟨a, hab, fun w => ?_⟩
      have : w ∈ Finset.univ.filter (F₁.graph.Adj v) ↔ w ∈ ({a, u} : Finset _) := by rw [hset]
      simpa [or_comm] using this
  rcases hex_x with ⟨x, hxv, hux_nbr⟩
  rcases hex_y with ⟨y, hyu, hvy_nbr⟩
  have hux : F₁.graph.Adj u x := (hux_nbr x).mpr (Or.inr rfl)
  have hvy : F₁.graph.Adj v y := (hvy_nbr y).mpr (Or.inr rfl)
  have hxu : x ≠ u := (F₁.graph.ne_of_adj hux).symm
  have hyv : y ≠ v := (F₁.graph.ne_of_adj hvy).symm
  have hxy : x ≠ y := fun h => hnoc ⟨x, hux, by rwa [h]⟩
  let e_uv : F₁.graph.edgeSet := ⟨s(u, v), hadj⟩
  let e_ux : F₁.graph.edgeSet := ⟨s(u, x), hux⟩
  let e_vy : F₁.graph.edgeSet := ⟨s(v, y), hvy⟩
  have hne_ex_ey : e_ux ≠ e_vy := fun h => by
    have : u ∈ (e_vy.1 : Sym2 _) := by rw [← h]; simp [e_ux]
    simp only [e_vy, Sym2.mem_iff] at this
    rcases this with h1 | h1
    · exact huv h1
    · exact hyu h1.symm
  have hna_ex_ey : ¬ F₁.graph.lineGraph.Adj e_ux e_vy := by
    rw [SimpleGraph.lineGraph_adj_iff_exists]
    rintro ⟨_, w, hw1, hw2⟩
    simp only [e_ux, e_vy, Sym2.mem_iff] at hw1 hw2
    rcases hw1 with rfl | rfl <;> rcases hw2 with h | h
    · exact huv h
    · exact hyu h.symm
    · exact hxv h
    · exact hxy h
  have hnbr_euv : ∀ e : F₁.graph.edgeSet, F₁.graph.lineGraph.Adj e_uv e ↔ e = e_ux ∨ e = e_vy := by
    intro e
    rw [SimpleGraph.lineGraph_adj_iff_exists]
    constructor
    · rintro ⟨hne, w, hw1, hw2⟩
      simp only [e_uv, Sym2.mem_iff] at hw1
      rcases e with ⟨e_val, he⟩
      induction e_val using Sym2.ind with
      | _ a b =>
        simp only [Sym2.mem_iff] at hw2
        rcases hw1 with rfl | rfl <;> rcases hw2 with rfl | rfl
        · rcases (hux_nbr b).mp he with rfl | rfl
          · exact (hne rfl).elim
          · left; rfl
        · rcases (hux_nbr a).mp (F₁.graph.adj_symm he) with rfl | rfl
          · exact (hne (Subtype.ext Sym2.eq_swap)).elim
          · left; exact Subtype.ext Sym2.eq_swap
        · rcases (hvy_nbr b).mp he with rfl | rfl
          · exact (hne (Subtype.ext Sym2.eq_swap)).elim
          · right; rfl
        · rcases (hvy_nbr a).mp (F₁.graph.adj_symm he) with rfl | rfl
          · exact (hne rfl).elim
          · right; exact Subtype.ext Sym2.eq_swap
    · rintro (rfl | rfl)
      · refine ⟨fun h => hxv (by
          have : x ∈ (e_uv.1 : Sym2 _) := by rw [h]; simp [e_ux]
          simp only [e_uv, Sym2.mem_iff] at this
          rcases this with h1 | h1
          · exact (hxu h1).elim
          · exact h1), u, by simp [e_uv], by simp [e_ux]⟩
      · refine ⟨fun h => hyu (by
          have : y ∈ (e_uv.1 : Sym2 _) := by rw [h]; simp [e_vy]
          simp only [e_uv, Sym2.mem_iff] at this
          rcases this with h1 | h1
          · exact h1
          · exact (hyv h1).elim), v, by simp [e_uv], by simp [e_vy]⟩
  -- Bijection between {e : F₁.graph.edgeSet // e ≠ e_uv} and F₂.graph.edgeSet via Sym2.map f
  have hmap_edge : ∀ e : F₁.graph.edgeSet, e ≠ e_uv → e.1.map f ∈ F₂.graph.edgeSet := by
    rintro ⟨e_val, he⟩ hne
    induction e_val using Sym2.ind with
    | _ a b =>
      show F₂.graph.Adj (f a) (f b)
      rw [hmap]
      refine ⟨fun h => ?_, a, b, rfl, rfl, he⟩
      rcases (hker a b).mp h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact F₁.graph.loopless.irrefl a he
      · exact hne rfl
      · exact hne (Subtype.ext Sym2.eq_swap)
  let fwd : {e : F₁.graph.edgeSet // e ≠ e_uv} → F₂.graph.edgeSet :=
    fun ⟨e, hne⟩ => ⟨e.1.map f, hmap_edge e hne⟩
  have hfwd_bij : Function.Bijective fwd := by
    constructor
    · rintro ⟨⟨e₁, he₁⟩, hne₁⟩ ⟨⟨e₂, he₂⟩, hne₂⟩ heq
      have hm : e₁.map f = e₂.map f := congrArg Subtype.val heq
      ext1
      ext1
      induction e₁ using Sym2.ind with
      | _ a b =>
        induction e₂ using Sym2.ind with
        | _ c d =>
          simp only [Sym2.map_pair_eq, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hm
          have hpair : ∀ p q r s (hpq : F₁.graph.Adj p q) (hrs : F₁.graph.Adj r s),
              (⟨s(p, q), hpq⟩ : F₁.graph.edgeSet) ≠ e_uv →
              (⟨s(r, s), hrs⟩ : F₁.graph.edgeSet) ≠ e_uv →
              f p = f r → f q = f s → p = r ∧ q = s := by
            intro p q r s hpq hrs hnp hnr hpr hqs
            rcases (hker p r).mp hpr with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · refine ⟨rfl, ?_⟩
              rcases (hker q s).mp hqs with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rfl
              · exact (hnoc ⟨p, F₁.graph.adj_symm hpq, F₁.graph.adj_symm hrs⟩).elim
              · exact (hnoc ⟨p, F₁.graph.adj_symm hrs, F₁.graph.adj_symm hpq⟩).elim
            · exfalso
              have hq : q = x := by
                rcases (hux_nbr q).mp hpq with rfl | rfl
                · exact (hnp rfl).elim
                · rfl
              have hs : s = y := by
                rcases (hvy_nbr s).mp hrs with rfl | rfl
                · exact (hnr (Subtype.ext Sym2.eq_swap)).elim
                · rfl
              rw [hq, hs] at hqs
              rcases (hker x y).mp hqs with h | ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hxy h
              · exact hxu h1
              · exact hxv h1
            · exfalso
              have hq : q = y := by
                rcases (hvy_nbr q).mp hpq with rfl | rfl
                · exact (hnp (Subtype.ext Sym2.eq_swap)).elim
                · rfl
              have hs : s = x := by
                rcases (hux_nbr s).mp hrs with rfl | rfl
                · exact (hnr rfl).elim
                · rfl
              rw [hq, hs] at hqs
              rcases (hker y x).mp hqs with h | ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hxy h.symm
              · exact hyu h1
              · exact hyv h1
          rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rcases hpair a b c d he₁ he₂ hne₁ hne₂ h1 h2 with ⟨rfl, rfl⟩
            rfl
          · have hne₂' : (⟨s(d, c), F₁.graph.adj_symm he₂⟩ : F₁.graph.edgeSet) ≠ e_uv := fun h =>
              hne₂ (Subtype.ext (Sym2.eq_swap.trans (congrArg Subtype.val h)))
            rcases hpair a b d c he₁ (F₁.graph.adj_symm he₂) hne₁ hne₂' h1 h2 with ⟨rfl, rfl⟩
            exact Sym2.eq_swap
    · rintro ⟨e₂, he₂⟩
      induction e₂ using Sym2.ind with
      | _ p q =>
        rcases (hmap p q).mp he₂ with ⟨hpq, a, b, rfl, rfl, hab⟩
        have hne : (⟨s(a, b), hab⟩ : F₁.graph.edgeSet) ≠ e_uv := fun h => by
          have : a = u ∧ b = v ∨ a = v ∧ b = u := by
            have h1 := congrArg Subtype.val h
            simpa [e_uv, Sym2.eq, Sym2.rel_iff'] using h1
          rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hpq hfu
          · exact hpq hfu.symm
        exact ⟨⟨⟨s(a, b), hab⟩, hne⟩, rfl⟩
  let eqvE : F₂.graph.edgeSet ≃ {e : F₁.graph.edgeSet // e ≠ e_uv} := (Equiv.ofBijective fwd hfwd_bij).symm
  have hfwd_eqv : ∀ a, fwd (eqvE a) = a := fun a => (Equiv.ofBijective fwd hfwd_bij).apply_symm_apply a
  let iso₁ := toFiniteGraphIso F₁.graph.lineGraph
  let iso₂ := toFiniteGraphIso F₂.graph.lineGraph
  let zFin : Fin (toFiniteGraph F₁.graph.lineGraph).order := iso₁.symm e_uv
  let fFin : Fin (toFiniteGraph F₂.graph.lineGraph).order ↪ Fin (toFiniteGraph F₁.graph.lineGraph).order :=
    { toFun := fun a => iso₁.symm (eqvE (iso₂ a)).1
      inj' := fun a b h => iso₂.injective (eqvE.injective (Subtype.ext (iso₁.symm.injective h))) }
  have hfFin_apply : ∀ a, fFin a = iso₁.symm (eqvE (iso₂ a)).1 := fun _ => rfl
  refine ⟨fFin, iso₁.symm e_ux, iso₁.symm e_vy,
    fun h => hne_ex_ey (iso₁.symm.injective h),
    fun h => hna_ex_ey (by simpa [iso₁] using iso₁.map_rel_iff.mpr h), ?_, ?_, ?_⟩
  · intro w
    have h1 : (toFiniteGraph F₁.graph.lineGraph).graph.Adj zFin w ↔
        F₁.graph.lineGraph.Adj e_uv (iso₁ w) := by
      rw [← iso₁.map_rel_iff]; simp [zFin]
    rw [h1, hnbr_euv]
    constructor
    · rintro (h | h)
      · left; exact iso₁.injective (by simp [h])
      · right; exact iso₁.injective (by simp [h])
    · rintro (rfl | rfl)
      · left; simp
      · right; simp
  · ext w
    simp only [Set.mem_range, Set.mem_setOf_eq, hfFin_apply]
    constructor
    · rintro ⟨a, rfl⟩ h
      exact (eqvE (iso₂ a)).2 (iso₁.symm.injective h)
    · intro hw
      have hne : iso₁ w ≠ e_uv := fun h => hw (iso₁.injective (by simp [iso₁, e_uv, h]))
      refine ⟨iso₂.symm (eqvE.symm ⟨iso₁ w, hne⟩), ?_⟩
      simp
  · intro a b
    have hlhs : (toFiniteGraph F₂.graph.lineGraph).graph.Adj a b ↔
        F₂.graph.lineGraph.Adj (iso₂ a) (iso₂ b) := iso₂.map_rel_iff.symm
    rw [hlhs]
    have hne_ab : a ≠ b ↔ iso₂ a ≠ iso₂ b := by
      constructor
      · intro h hab; exact h (iso₂.injective hab)
      · intro h hab; exact h (by rw [hab])
    have hr1 : (toFiniteGraph F₁.graph.lineGraph).graph.Adj (fFin a) (fFin b) ↔
        F₁.graph.lineGraph.Adj (eqvE (iso₂ a)).1 (eqvE (iso₂ b)).1 := by
      rw [← iso₁.map_rel_iff, hfFin_apply, hfFin_apply]; simp
    have hr2 : (toFiniteGraph F₁.graph.lineGraph).graph.Adj (fFin a) zFin ↔
        F₁.graph.lineGraph.Adj (eqvE (iso₂ a)).1 e_uv := by
      rw [← iso₁.map_rel_iff, hfFin_apply]; simp [zFin]
    have hr3 : (toFiniteGraph F₁.graph.lineGraph).graph.Adj (fFin b) zFin ↔
        F₁.graph.lineGraph.Adj (eqvE (iso₂ b)).1 e_uv := by
      rw [← iso₁.map_rel_iff, hfFin_apply]; simp [zFin]
    rw [hr1, hr2, hr3]
    set ea := eqvE (iso₂ a)
    set eb := eqvE (iso₂ b)
    have hea : iso₂ a = fwd ea := (hfwd_eqv (iso₂ a)).symm
    have heb : iso₂ b = fwd eb := (hfwd_eqv (iso₂ b)).symm
    rw [hea, heb, SimpleGraph.lineGraph_adj_iff_exists]
    have hne_fwd : fwd ea ≠ fwd eb ↔ a ≠ b := by
      constructor
      · intro h hab; exact h (by rw [← hea, ← heb, hab])
      · intro h hab; exact h (iso₂.injective (by rw [hea, heb, hab]))
    rw [hne_fwd]
    apply and_congr_right
    intro hab
    have hne_eab : ea.1 ≠ eb.1 := fun h => hab (iso₂.injective (eqvE.injective (Subtype.ext h)))
    rw [SimpleGraph.lineGraph_adj_iff_exists,
      SimpleGraph.lineGraph_adj_iff_exists, SimpleGraph.lineGraph_adj_iff_exists]
    simp only [hne_eab, ea.2, eb.2, ne_eq, not_false_eq_true, true_and]
    constructor
    · rintro ⟨w, hw1, hw2⟩
      simp only [fwd, Sym2.mem_map] at hw1 hw2
      rcases hw1 with ⟨p, hp, rfl⟩
      rcases hw2 with ⟨q, hq, hfq⟩
      rcases (hker q p).mp hfq with h | ⟨hq_u, hp_v⟩ | ⟨hq_v, hp_u⟩
      · left; exact ⟨p, hp, h ▸ hq⟩
      · right; exact ⟨⟨p, hp, by simp [e_uv, hp_v]⟩, ⟨q, hq, by simp [e_uv, hq_u]⟩⟩
      · right; exact ⟨⟨p, hp, by simp [e_uv, hp_u]⟩, ⟨q, hq, by simp [e_uv, hq_v]⟩⟩
    · rintro (⟨p, hp1, hp2⟩ | ⟨⟨p, hp1, hp2⟩, ⟨q, hq1, hq2⟩⟩)
      · exact ⟨f p, Sym2.mem_map.mpr ⟨p, hp1, rfl⟩, Sym2.mem_map.mpr ⟨p, hp2, rfl⟩⟩
      · simp only [e_uv, Sym2.mem_iff] at hp2 hq2
        rcases hp2 with rfl | rfl <;> rcases hq2 with hq2 | hq2
        · exact ⟨f p, Sym2.mem_map.mpr ⟨p, hp1, rfl⟩, Sym2.mem_map.mpr ⟨q, hq1, by rw [hq2]⟩⟩
        · exact ⟨f p, Sym2.mem_map.mpr ⟨p, hp1, rfl⟩, Sym2.mem_map.mpr ⟨q, hq1, by rw [hq2, ← hfu]⟩⟩
        · exact ⟨f p, Sym2.mem_map.mpr ⟨p, hp1, rfl⟩, Sym2.mem_map.mpr ⟨q, hq1, by rw [hq2, hfu]⟩⟩
        · exact ⟨f p, Sym2.mem_map.mpr ⟨p, hp1, rfl⟩, Sym2.mem_map.mpr ⟨q, hq1, by rw [hq2]⟩⟩

lemma lift_lineGraph_suppression {F₁ G₁ G₂ : FiniteGraph}
    (hs : Suppression G₁ G₂) (iso₁ : F₁.graph.lineGraph ≃g G₁.graph) :
    ∃ F₂ : FiniteGraph, DegreeTwoContraction F₁ F₂ ∧ Nonempty (F₂.graph.lineGraph ≃g G₂.graph) := by
  let isoL₁ := toFiniteGraphIso F₁.graph.lineGraph
  let e1 : (toFiniteGraph F₁.graph.lineGraph).graph ≃g G₁.graph := isoL₁.trans iso₁
  rw [suppression_iff_exists_at] at hs
  rcases hs with ⟨zG, fG, hsG⟩
  have hsL := suppressionAt_iso hsG e1.symm (RelIso.refl _)
  set zL := e1.symm zG
  rcases hsL with ⟨xL, yL, hxLyL, hnaL, hzL, hrangeL, hadjL⟩
  let e_uv : F₁.graph.edgeSet := isoL₁ zL
  let e₁ : F₁.graph.edgeSet := isoL₁ xL
  let e₂ : F₁.graph.edgeSet := isoL₁ yL
  have he12 : e₁ ≠ e₂ := fun h => hxLyL (isoL₁.injective h)
  have hna12 : ¬ F₁.graph.lineGraph.Adj e₁ e₂ := fun h => hnaL (isoL₁.map_rel_iff.mp h)
  rcases heuv_eq : isoL₁ zL with ⟨e_val, he_uv⟩
  have hnbr_euv : ∀ e : F₁.graph.edgeSet, F₁.graph.lineGraph.Adj ⟨e_val, he_uv⟩ e ↔ e = e₁ ∨ e = e₂ := by
    intro e
    have h1 : F₁.graph.lineGraph.Adj ⟨e_val, he_uv⟩ e ↔
        (toFiniteGraph F₁.graph.lineGraph).graph.Adj zL (isoL₁.symm e) := by
      rw [← isoL₁.map_rel_iff, heuv_eq]; simp
    rw [h1, hzL]
    constructor
    · rintro (h | h)
      · left; have := congrArg isoL₁ h; simpa [e₁] using this
      · right; have := congrArg isoL₁ h; simpa [e₂] using this
    · rintro (rfl | rfl)
      · left; simp [e₁]
      · right; simp [e₂]
  have hex_uv : ∃ u v : Fin F₁.order, e_val = s(u, v) ∧ F₁.graph.Adj u v := by
    induction e_val using Sym2.ind with
    | _ u v => exact ⟨u, v, rfl, he_uv⟩
  rcases hex_uv with ⟨u, v, he_val_eq, hadj⟩
  have huv : u ≠ v := F₁.graph.ne_of_adj hadj
  -- Show e₁ and e₂ cannot both contain u, nor both contain v
  have hnot_both_u : ¬ (u ∈ (e₁.1 : Sym2 _) ∧ u ∈ (e₂.1 : Sym2 _)) := fun ⟨h1, h2⟩ =>
    hna12 ((SimpleGraph.lineGraph_adj_iff_exists).mpr ⟨he12, u, h1, h2⟩)
  have hnot_both_v : ¬ (v ∈ (e₁.1 : Sym2 _) ∧ v ∈ (e₂.1 : Sym2 _)) := fun ⟨h1, h2⟩ =>
    hna12 ((SimpleGraph.lineGraph_adj_iff_exists).mpr ⟨he12, v, h1, h2⟩)
  have he1_adj : F₁.graph.lineGraph.Adj ⟨e_val, he_uv⟩ e₁ := (hnbr_euv e₁).mpr (Or.inl rfl)
  have he2_adj : F₁.graph.lineGraph.Adj ⟨e_val, he_uv⟩ e₂ := (hnbr_euv e₂).mpr (Or.inr rfl)
  have he1_uv : u ∈ (e₁.1 : Sym2 _) ∨ v ∈ (e₁.1 : Sym2 _) := by
    rcases ((SimpleGraph.lineGraph_adj_iff_exists).mp he1_adj).2 with ⟨w, hw1, hw2⟩
    simp only [he_val_eq, Sym2.mem_iff] at hw1
    rcases hw1 with rfl | rfl
    · left; exact hw2
    · right; exact hw2
  have he2_uv : u ∈ (e₂.1 : Sym2 _) ∨ v ∈ (e₂.1 : Sym2 _) := by
    rcases ((SimpleGraph.lineGraph_adj_iff_exists).mp he2_adj).2 with ⟨w, hw1, hw2⟩
    simp only [he_val_eq, Sym2.mem_iff] at hw1
    rcases hw1 with rfl | rfl
    · left; exact hw2
    · right; exact hw2
  -- So one of e₁, e₂ is incident to u (say e_u) and the other to v (say e_v)
  have hdeg_split : ∃ e_u e_v : F₁.graph.edgeSet,
      ({e_u, e_v} : Set F₁.graph.edgeSet) = {e₁, e₂} ∧
      u ∈ (e_u.1 : Sym2 _) ∧ v ∉ (e_u.1 : Sym2 _) ∧
      v ∈ (e_v.1 : Sym2 _) ∧ u ∉ (e_v.1 : Sym2 _) := by
    rcases he1_uv with h1u | h1v <;> rcases he2_uv with h2u | h2v
    · exact (hnot_both_u ⟨h1u, h2u⟩).elim
    · refine ⟨e₁, e₂, rfl, h1u, fun h1v => hnot_both_v ⟨h1v, h2v⟩, h2v, fun h2u => hnot_both_u ⟨h1u, h2u⟩⟩
    · refine ⟨e₂, e₁, Set.pair_comm e₂ e₁, h2u, fun h2v => hnot_both_v ⟨h1v, h2v⟩, h1v,
        fun h1u => hnot_both_u ⟨h1u, h2u⟩⟩
    · exact (hnot_both_v ⟨h1v, h2v⟩).elim
  rcases hdeg_split with ⟨e_u, e_v, hpair, hu_eu, hv_neu, hv_ev, hu_nev⟩
  have hmem_pair : ∀ e, e = e₁ ∨ e = e₂ ↔ e = e_u ∨ e = e_v := fun e => by
    have : e ∈ ({e_u, e_v} : Set F₁.graph.edgeSet) ↔ e ∈ ({e₁, e₂} : Set F₁.graph.edgeSet) := by rw [hpair]
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using this.symm
  -- Extract other endpoints x of e_u and y of e_v
  have hex_x : ∃ x, e_u.1 = s(u, x) ∧ F₁.graph.Adj u x := by
    rcases e_u with ⟨ev, hev⟩
    induction ev using Sym2.ind with
    | _ a b =>
      simp only [Sym2.mem_iff] at hu_eu
      rcases hu_eu with rfl | rfl
      · exact ⟨b, rfl, hev⟩
      · exact ⟨a, Sym2.eq_swap, F₁.graph.adj_symm hev⟩
  have hex_y : ∃ y, e_v.1 = s(v, y) ∧ F₁.graph.Adj v y := by
    rcases e_v with ⟨ev, hev⟩
    induction ev using Sym2.ind with
    | _ a b =>
      simp only [Sym2.mem_iff] at hv_ev
      rcases hv_ev with rfl | rfl
      · exact ⟨b, rfl, hev⟩
      · exact ⟨a, Sym2.eq_swap, F₁.graph.adj_symm hev⟩
  rcases hex_x with ⟨x, heu_eq, hux⟩
  rcases hex_y with ⟨y, hev_eq, hvy⟩
  have hxv : x ≠ v := fun h => hv_neu (by rw [heu_eq, h]; simp)
  have hyu : y ≠ u := fun h => hu_nev (by rw [hev_eq, h]; simp)
  have hdu : degree F₁ u = 2 := by
    rw [degree_eq_card_neighborFinset]
    have hset : Finset.univ.filter (F₁.graph.Adj u) = {v, x} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hw
        by_cases hwv : w = v
        · left; exact hwv
        · right
          let ew : F₁.graph.edgeSet := ⟨s(u, w), hw⟩
          have hew_ne : ew ≠ ⟨e_val, he_uv⟩ := fun h => by
            have h' : s(u, w) = e_val := congrArg Subtype.val h
            have : w ∈ (e_val : Sym2 _) := by rw [← h']; simp
            rw [he_val_eq, Sym2.mem_iff] at this
            rcases this with rfl | rfl
            · exact F₁.graph.loopless.irrefl _ hw
            · exact hwv rfl
          have hew_adj : F₁.graph.lineGraph.Adj ⟨e_val, he_uv⟩ ew :=
            (SimpleGraph.lineGraph_adj_iff_exists).mpr ⟨hew_ne.symm, u, by simp [he_val_eq], by simp [ew]⟩
          rcases (hmem_pair ew).mp ((hnbr_euv ew).mp hew_adj) with h | h
          · have h1 : w ∈ (e_u.1 : Sym2 _) := by rw [← h]; simp [ew]
            rw [heu_eq, Sym2.mem_iff] at h1
            rcases h1 with rfl | rfl
            · exact (F₁.graph.loopless.irrefl _ hw).elim
            · rfl
          · exfalso
            apply hu_nev
            rw [← h]; simp [ew]
      · rintro (rfl | rfl)
        · exact hadj
        · exact hux
    rw [hset, Finset.card_pair hxv.symm]
  have hdv : degree F₁ v = 2 := by
    rw [degree_eq_card_neighborFinset]
    have hset : Finset.univ.filter (F₁.graph.Adj v) = {u, y} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hw
        by_cases hwu : w = u
        · left; exact hwu
        · right
          let ew : F₁.graph.edgeSet := ⟨s(v, w), hw⟩
          have hew_ne : ew ≠ ⟨e_val, he_uv⟩ := fun h => by
            have h' : s(v, w) = e_val := congrArg Subtype.val h
            have : w ∈ (e_val : Sym2 _) := by rw [← h']; simp
            rw [he_val_eq, Sym2.mem_iff] at this
            rcases this with rfl | rfl
            · exact hwu rfl
            · exact F₁.graph.loopless.irrefl _ hw
          have hew_adj : F₁.graph.lineGraph.Adj ⟨e_val, he_uv⟩ ew :=
            (SimpleGraph.lineGraph_adj_iff_exists).mpr ⟨hew_ne.symm, v, by simp [he_val_eq], by simp [ew]⟩
          rcases (hmem_pair ew).mp ((hnbr_euv ew).mp hew_adj) with h | h
          · exfalso
            apply hv_neu
            rw [← h]; simp [ew]
          · have h1 : w ∈ (e_v.1 : Sym2 _) := by rw [← h]; simp [ew]
            rw [hev_eq, Sym2.mem_iff] at h1
            rcases h1 with rfl | rfl
            · exact (F₁.graph.loopless.irrefl _ hw).elim
            · rfl
      · rintro (rfl | rfl)
        · exact F₁.graph.adj_symm hadj
        · exact hvy
    rw [hset, Finset.card_pair hyu.symm]
  have hnoc : ¬ ∃ w, F₁.graph.Adj u w ∧ F₁.graph.Adj v w := by
    rintro ⟨w, hwu, hwv⟩
    have hw_ne_v : w ≠ v := F₁.graph.ne_of_adj (F₁.graph.adj_symm hwv)
    have hw_ne_u : w ≠ u := F₁.graph.ne_of_adj (F₁.graph.adj_symm hwu)
    let ew1 : F₁.graph.edgeSet := ⟨s(u, w), hwu⟩
    let ew2 : F₁.graph.edgeSet := ⟨s(v, w), hwv⟩
    have hew1_ne : ew1 ≠ ⟨e_val, he_uv⟩ := fun h => by
      have h' : s(u, w) = e_val := congrArg Subtype.val h
      have : w ∈ (e_val : Sym2 _) := by rw [← h']; simp
      rw [he_val_eq, Sym2.mem_iff] at this
      rcases this with rfl | rfl
      · exact hw_ne_u rfl
      · exact hw_ne_v rfl
    have hew2_ne : ew2 ≠ ⟨e_val, he_uv⟩ := fun h => by
      have h' : s(v, w) = e_val := congrArg Subtype.val h
      have : w ∈ (e_val : Sym2 _) := by rw [← h']; simp
      rw [he_val_eq, Sym2.mem_iff] at this
      rcases this with rfl | rfl
      · exact hw_ne_u rfl
      · exact hw_ne_v rfl
    have h1 : ew1 = e₁ ∨ ew1 = e₂ :=
      (hnbr_euv ew1).mp ((SimpleGraph.lineGraph_adj_iff_exists).mpr ⟨hew1_ne.symm, u, by simp [he_val_eq], by simp [ew1]⟩)
    have h2 : ew2 = e₁ ∨ ew2 = e₂ :=
      (hnbr_euv ew2).mp ((SimpleGraph.lineGraph_adj_iff_exists).mpr ⟨hew2_ne.symm, v, by simp [he_val_eq], by simp [ew2]⟩)
    have hew12_ne : ew1 ≠ ew2 := fun h => by
      have : u ∈ (ew2.1 : Sym2 _) := by rw [← h]; simp [ew1]
      simp only [ew2, Sym2.mem_iff] at this
      rcases this with h' | h'
      · exact huv h'
      · exact hw_ne_u h'.symm
    have hadj12 : F₁.graph.lineGraph.Adj ew1 ew2 :=
      (SimpleGraph.lineGraph_adj_iff_exists).mpr ⟨hew12_ne, w, by simp [ew1], by simp [ew2]⟩
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact hew12_ne (h1.trans h2.symm)
    · rw [h1, h2] at hadj12; exact hna12 hadj12
    · rw [h1, h2] at hadj12; exact hna12 (F₁.graph.lineGraph.adj_symm hadj12)
    · exact hew12_ne (h1.trans h2.symm)
  -- Contract u - v in F₁ to get F₂
  let F₂ := contractGraph F₁ u v hadj
  have hc₂ : ContractEdge F₁ F₂ u v := contractEdge_contractGraph F₁ u v hadj
  have hdc : DegreeTwoContraction F₁ F₂ := ⟨u, v, hc₂, hdu, hdv, hnoc⟩
  rcases degreeTwoContraction_to_lineGraph_suppression_at hc₂ hdu hdv hnoc with ⟨f2, hs2⟩
  have hzL_eq : zL = (toFiniteGraphIso F₁.graph.lineGraph).symm ⟨s(u, v), hadj⟩ := by
    apply isoL₁.injective
    have h1 : isoL₁ ((toFiniteGraphIso F₁.graph.lineGraph).symm ⟨s(u, v), hadj⟩) = ⟨s(u, v), hadj⟩ :=
      RelIso.apply_symm_apply _ _
    rw [h1, heuv_eq]
    ext1
    exact he_val_eq
  rw [← hzL_eq] at hs2
  have hsL' : SuppressionAt (toFiniteGraph F₁.graph.lineGraph) G₂ zL _ :=
    ⟨xL, yL, hxLyL, hnaL, hzL, hrangeL, hadjL⟩
  rcases suppressionAt_unique hs2 hsL' with ⟨hiso⟩
  exact ⟨F₂, hdc, ⟨(toFiniteGraphIso F₂.graph.lineGraph).symm.trans hiso⟩⟩

lemma conjunct4 (H : FiniteGraph) :
    IsInducedTopologicalMinor H (oneSubdivision H).lineGraph ↔
      ∃ F T : FiniteGraph, Nonempty (SimpleGraph.Copy F.graph (oneSubdivision H)) ∧
        Relation.ReflTransGen DegreeTwoContraction F T ∧ Nonempty (T.graph.lineGraph ≃g H.graph) := by
  constructor
  · rintro ⟨S, hsub, ⟨emb⟩⟩
    -- Build F as a subgraph of oneSubdivision H with edges = Set.range emb
    let V := Fin H.order ⊕ H.graph.edgeSet
    let G_F : SimpleGraph V :=
      { Adj := fun a b => ∃ h : (oneSubdivision H).Adj a b, ⟨s(a, b), h⟩ ∈ Set.range emb
        symm := ⟨fun a b ⟨h, s, hs⟩ => ⟨(oneSubdivision H).adj_symm h, s, by
          ext1; rw [hs]; exact Sym2.eq_swap⟩⟩
        loopless := ⟨fun a ⟨h, _⟩ => (oneSubdivision H).loopless.irrefl a h⟩ }
    let F := toFiniteGraph G_F
    let isoF := toFiniteGraphIso G_F
    have hcopy : SimpleGraph.Copy F.graph (oneSubdivision H) :=
      { toHom :=
          { toFun := isoF
            map_rel' := fun {a b} hab => (isoF.map_rel_iff.mpr hab).1 }
        injective' := isoF.injective }
    -- Show F.graph.lineGraph ≃g S.graph
    have hGF_iso : G_F.lineGraph ≃g S.graph := by
      have hmem : ∀ e : G_F.edgeSet, ∃ s : Fin S.order, (emb s).1 = e.1 := by
        rintro ⟨e_val, he⟩
        induction e_val using Sym2.ind with
        | _ a b =>
          rcases he with ⟨_, s, hs⟩
          exact ⟨s, congrArg Subtype.val hs⟩
      let toS : G_F.edgeSet → Fin S.order := fun e => Classical.choose (hmem e)
      have htoS : ∀ e, (emb (toS e)).1 = e.1 := fun e => Classical.choose_spec (hmem e)
      let invS : Fin S.order → G_F.edgeSet := fun s =>
        ⟨(emb s).1, by
          rcases h1 : emb s with ⟨e_val, he⟩
          induction e_val using Sym2.ind with
          | _ a b =>
            exact ⟨he, s, h1⟩⟩
      refine ⟨⟨toS, invS, ?_, ?_⟩, ?_⟩
      · intro e
        ext1
        show (emb (toS e)).1 = e.1
        exact htoS e
      · intro s
        apply emb.injective
        ext1
        exact htoS (invS s)
      · intro e₁ e₂
        change S.graph.Adj (toS e₁) (toS e₂) ↔ G_F.lineGraph.Adj e₁ e₂
        rw [← emb.map_rel_iff]
        rw [SimpleGraph.lineGraph_adj_iff_exists, SimpleGraph.lineGraph_adj_iff_exists]
        have hne : emb (toS e₁) ≠ emb (toS e₂) ↔ e₁ ≠ e₂ := by
          constructor
          · intro h heq; exact h (by rw [heq])
          · intro h heq; exact h (Subtype.ext (by rw [← htoS e₁, ← htoS e₂, heq]))
        rw [hne, htoS e₁, htoS e₂]
    have hF_iso : F.graph.lineGraph ≃g S.graph := (isoF.lineGraph).trans hGF_iso
    -- Now induct on hsub : IsSubdivision H S
    have hlift : ∀ S : FiniteGraph, IsSubdivision H S →
        ∀ F : FiniteGraph, Nonempty (F.graph.lineGraph ≃g S.graph) →
        ∃ T : FiniteGraph, Relation.ReflTransGen DegreeTwoContraction F T ∧
          Nonempty (T.graph.lineGraph ≃g H.graph) := by
      intro S hsub
      induction hsub using Relation.ReflTransGen.head_induction_on with
      | refl =>
        intro F hF
        exact ⟨F, Relation.ReflTransGen.refl, hF⟩
      | @head S₁ S₂ hstep _ ih =>
        intro F ⟨isoFS⟩
        rcases hstep with hs | he
        · rcases lift_lineGraph_suppression hs isoFS with ⟨F₂, hdc, hF₂⟩
          rcases ih F₂ hF₂ with ⟨T, hchain, hT⟩
          exact ⟨T, Relation.ReflTransGen.head hdc hchain, hT⟩
        · obtain ⟨e⟩ := he
          exact ih F ⟨isoFS.trans e⟩
    rcases hlift S hsub F ⟨hF_iso⟩ with ⟨T, hchain, hT⟩
    exact ⟨F, T, ⟨hcopy⟩, hchain, hT⟩
  · rintro ⟨F, T, ⟨hcopy⟩, hchain, ⟨hTiso⟩⟩
    -- Induction on hchain gives IsSubdivision H (toFiniteGraph F.graph.lineGraph)
    have hsub : IsSubdivision H (toFiniteGraph F.graph.lineGraph) := by
      clear hcopy
      induction hchain using Relation.ReflTransGen.head_induction_on with
      | refl =>
        have hiso : (toFiniteGraph T.graph.lineGraph).graph ≃g H.graph :=
          (toFiniteGraphIso T.graph.lineGraph).trans hTiso
        exact Relation.ReflTransGen.head (Or.inr ⟨hiso⟩) Relation.ReflTransGen.refl
      | @head F₁ F₂ hdc _ ih =>
        rcases hdc with ⟨u, v, hc, hdu, hdv, hnoc⟩
        rcases degreeTwoContraction_to_lineGraph_suppression_at hc hdu hdv hnoc with ⟨f, hs⟩
        have hsup : Suppression (toFiniteGraph F₁.graph.lineGraph) (toFiniteGraph F₂.graph.lineGraph) :=
          (suppression_iff_exists_at _ _).mpr ⟨_, f, hs⟩
        exact Relation.ReflTransGen.head (Or.inl hsup) ih
    have hemb : (toFiniteGraph F.graph.lineGraph).graph ↪g (oneSubdivision H).lineGraph :=
      (toFiniteGraphIso F.graph.lineGraph).toEmbedding.trans hcopy.toLineGraphEmbedding
    exact ⟨toFiniteGraph F.graph.lineGraph, hsub, ⟨hemb⟩⟩

end OMA.P_mo_380218

theorem OMA.solution : type_of% @OMA.S_mo_380218.main := by
  exact ⟨OMA.P_mo_380218.conjunct1, OMA.P_mo_380218.conjunct2,
    OMA.P_mo_380218.conjunct3, OMA.P_mo_380218.conjunct4⟩

