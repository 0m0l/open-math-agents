import OMAStatements.S_mo_508907

-- Adapted from the Apache-2.0 open batch PR #186568 by xor2k.

open OMA.S_mo_508907

namespace OMA.Mo508907

open Finset

private lemma card_apply {m n : ℕ} {f : Cube m → Cube n} (hf : Cotransverse f)
    (x : Cube m) : (f x).card = (f ∅).card + x.card := by
  induction x using Finset.induction_on with
  | empty => simp
  | @insert i x hi ih =>
    obtain ⟨j, hj, hj'⟩ := hf.2 x (insert i x) ⟨i, hi, rfl⟩
    rw [hj', card_insert_of_notMem hj, card_insert_of_notMem hi, ih, Nat.add_assoc]

/-- The image of a maximal chain has the same number of steps. -/
private lemma dimension_le {m n : ℕ} {f : Cube m → Cube n} (hf : Cotransverse f) : m ≤ n := by
  have h := (f univ).card_le_univ
  rw [card_apply hf] at h
  simp only [card_univ, Fintype.card_fin] at h
  omega

private lemma card_endomap {n : ℕ} {f : Cube n → Cube n} (hf : Cotransverse f)
    (x : Cube n) : (f x).card = x.card := by
  have h := (f univ).card_le_univ
  rw [card_apply hf] at h
  simp only [card_univ, Fintype.card_fin] at h
  have hz : (f ∅).card = 0 := by omega
  rw [card_apply hf, hz, zero_add]

private lemma cotransverse_of_card {m n : ℕ} {f : Cube m → Cube n} {k : ℕ}
    (hf : Monotone f) (hc : ∀ x, (f x).card = k + x.card) : Cotransverse f := by
  constructor
  · intro x y h
    apply lt_of_le_of_ne (hf h.le)
    intro he
    have hlt := card_lt_card h
    have hec := congrArg Finset.card he
    rw [hc, hc] at hec
    omega
  · rintro x _ ⟨i, hi, rfl⟩
    have hsub := hf (subset_insert i x)
    have hcard : ((f (insert i x)) \ f x).card = 1 := by
      rw [card_sdiff_of_subset hsub, hc, hc, card_insert_of_notMem hi]
      omega
    obtain ⟨j, hj⟩ := card_eq_one.mp hcard
    have hjm : j ∈ f (insert i x) \ f x := by rw [hj]; simp
    obtain ⟨hjy, hjx⟩ := mem_sdiff.mp hjm
    refine ⟨j, hjx, (eq_of_subset_of_card_le (insert_subset hjy hsub) ?_).symm⟩
    rw [hc, card_insert_of_notMem hi, card_insert_of_notMem hjx, hc]
    omega

private lemma cotransverse_comp {m k n : ℕ} {g : Cube m → Cube k} {f : Cube k → Cube n}
    (hf : Cotransverse f) (hg : Cotransverse g) : Cotransverse (f ∘ g) :=
  ⟨hf.1.comp hg.1, fun x y h => hf.2 _ _ (hg.2 x y h)⟩

private lemma cotransverse_face {m n : ℕ} {f : Cube m → Cube n}
    (hf : IsFace f) : Cotransverse f := by
  obtain ⟨e, c, hd, he⟩ := hf
  rw [show f = (fun x => c ∪ x.map e.toEmbedding) from funext he]
  apply cotransverse_of_card (k := c.card)
  · intro x y h
    exact union_subset_union_right (map_subset_map.mpr h)
  · intro x
    rw [card_union_of_disjoint (hd.mono_right (map_subset_map.mpr (subset_univ x))),
      card_map]

private lemma symmetry_cotransverse {n : ℕ} (e : Equiv.Perm (Fin n)) :
    Cotransverse (symmetry e) := by
  apply cotransverse_of_card (k := 0)
  · intro x y h
    exact map_subset_map.mpr h
  · simp [symmetry, card_map]

/-- Distinct outgoing directions at the bottom vertex determine the whole map. -/
private lemma injective_of_distinct_atoms {m n : ℕ} {f : Cube m → Cube n}
    (hf : Cotransverse f) (hi : Function.Injective (fun i : Fin m => f {i})) :
    Function.Injective f := by
  have hstep (i : Fin m) : Step (f ∅) (f {i}) := hf.2 ∅ {i} ⟨i, by simp, rfl⟩
  choose a ha he using hstep
  have hai : Function.Injective a := fun i j h => hi (show f {i} = f {j} by rw [he i, he j, h])
  let e : Fin m ↪ Fin n := ⟨a, hai⟩
  have hd (x : Cube m) : Disjoint (f ∅) (x.map e) := by
    rw [Finset.disjoint_right]
    rintro _ hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact ha i
  have hform (x : Cube m) : f x = f ∅ ∪ x.map e := by
    symm
    apply eq_of_subset_of_card_le
    · apply union_subset (hf.1.monotone (empty_subset _))
      rintro _ hx
      obtain ⟨i, hi', rfl⟩ := mem_map.mp hx
      have h := hf.1.monotone (singleton_subset_iff.mpr hi')
      rw [he i] at h
      exact h (mem_insert_self _ _)
    · rw [card_apply hf, card_union_of_disjoint (hd x), card_map]
  intro x y hxy
  apply map_injective e
  -- Cancel the common disjoint part by set difference, as in mo-391406.
  have h := congrArg (fun z => z \ f ∅) (show f ∅ ∪ x.map e = f ∅ ∪ y.map e by
    rw [← hform x, ← hform y, hxy])
  rwa [union_sdiff_cancel_left (hd x), union_sdiff_cancel_left (hd y)] at h

private lemma wide_eq_id {n : ℕ} {g : Cube n → Cube n}
    (hg : Wide g) (hi : Function.Injective g) : g = id := by
  have hid : IsFace (id : Cube n → Cube n) := by
    refine ⟨RelEmbedding.refl ((· ≤ ·) : Fin n → Fin n → Prop), ∅, by simp, fun x => ?_⟩
    change x = ∅ ∪ x.map (Function.Embedding.refl _)
    simp
  obtain ⟨e, c, hd, he⟩ := hg.2 n id hid hi
  have hmap : e.toEmbedding = Function.Embedding.refl (Fin n) :=
    Function.Embedding.ext_iff.mpr (congrFun e.strictMono.eq_id)
  have hc : c = ∅ := by
    simpa [hmap, Finset.disjoint_iff_inter_eq_empty] using hd
  funext x
  simpa [hc, hmap] using he x

private lemma generated_dimension_le {m n : ℕ} {f : Cube m → Cube n}
    (hf : Generated f) : m ≤ n := by
  induction hf with
  | identity => exact le_rfl
  | preWide hg _ ih => exact (dimension_le hg.1).trans ih
  | preSymm _ _ ih => exact ih

private def squareEmbedding {n : ℕ} {i j : Fin n} (hij : i < j) : Fin 2 ↪o Fin n :=
  OrderEmbedding.ofStrictMono ![i, j] (by
    intro x y h
    fin_cases x <;> fin_cases y
    · exact (show ¬ (0 : Fin 2) < 0 by decide) h |>.elim
    · change i < j
      exact hij
    · exact (show ¬ (1 : Fin 2) < 0 by decide) h |>.elim
    · exact (show ¬ (1 : Fin 2) < 1 by decide) h |>.elim)

/-- On an injective square restriction, a wide map preserves the order of the two axes. -/
private lemma wide_square_order {m n : ℕ} {g : Cube m → Cube n} (hg : Wide g)
    {i j c : Fin m} (hij : i < j) (hci : c ≠ i) (hcj : c ≠ j)
    {a r s : Fin n} (hr : r ≠ a) (hs : s ≠ a) (hrs : r ≠ s)
    (hc : g {c} = {a}) (hi : g {c, i} = {a, r}) (hj : g {c, j} = {a, s}) :
    r < s := by
  let e := squareEmbedding hij
  have he0 : e 0 = i := rfl
  have he1 : e 1 = j := rfl
  let δ : Cube 2 → Cube m := fun x => {c} ∪ x.map e.toEmbedding
  have hδ : IsFace δ := by
    refine ⟨e, {c}, Finset.disjoint_left.mpr ?_, fun _ => rfl⟩
    intro x hx hm
    have hxc := mem_singleton.mp hx
    obtain ⟨z, _, hz⟩ := mem_map.mp hm
    change e z = x at hz
    rw [hxc] at hz
    fin_cases z
    · exact hci (hz.symm.trans he0)
    · exact hcj (hz.symm.trans he1)
  have h0 : (g ∘ δ) {0} = {a, r} := by
    simpa [δ, he0, Function.comp_apply] using hi
  have h1 : (g ∘ δ) {1} = {a, s} := by
    simpa [δ, he1, Function.comp_apply] using hj
  have hne : ({a, r} : Cube n) ≠ {a, s} := by
    intro h
    have hmem : r ∈ ({a, s} : Cube n) := h ▸ (by simp : r ∈ ({a, r} : Cube n))
    simp [hr, hrs] at hmem
  have hinj : Function.Injective (g ∘ δ) := by
    apply injective_of_distinct_atoms (cotransverse_comp hg.1 (cotransverse_face hδ))
    intro x y hxy
    fin_cases x <;> fin_cases y
    · rfl
    · exact (hne (h0.symm.trans (hxy.trans h1))).elim
    · exact (hne (h0.symm.trans (hxy.symm.trans h1))).elim
    · rfl
  obtain ⟨e', b, _, hface⟩ := hg.2 2 δ hδ hinj
  have hb : b = {a} := by
    simpa [δ, hc, Function.comp_apply] using (hface ∅).symm
  have hmap0 : e' 0 = r := by
    have hmem : r ∈ (g ∘ δ) {0} := by rw [h0]; simp
    rw [hface, hb] at hmem
    simpa [hr, eq_comm] using hmem
  have hmap1 : e' 1 = s := by
    have hmem : s ∈ (g ∘ δ) {1} := by rw [h1]; simp
    rw [hface, hb] at hmem
    simpa [hs, eq_comm] using hmem
  simpa [hmap0, hmap1] using e'.strictMono (show (0 : Fin 2) < 1 by decide)

private lemma wide_square_compare {m n : ℕ} {g : Cube m → Cube n} (hg : Wide g)
    {i j c : Fin m} (hij : i ≠ j) (hci : c ≠ i) (hcj : c ≠ j)
    {a r s : Fin n} (hr : r ≠ a) (hs : s ≠ a) (hrs : r ≠ s)
    (hc : g {c} = {a}) (hi : g {c, i} = {a, r}) (hj : g {c, j} = {a, s}) :
    i < j ↔ r < s := by
  refine ⟨fun h => wide_square_order hg h hci hcj hr hs hrs hc hi hj, fun h => ?_⟩
  rcases lt_or_gt_of_ne hij with h' | h'
  · exact h'
  · exact (lt_asymm h (wide_square_order hg h' hcj hci hs hr hrs.symm hc hj hi)).elim

/-- The two colour classes are a four-vertex path and its complement. -/
private def redEdge : Fin 3 → Fin 4 × Fin 4 := ![(0, 1), (1, 2), (2, 3)]

private def blueEdge : Fin 3 → Fin 4 × Fin 4 := ![(0, 2), (0, 3), (1, 3)]

private def edge {n : ℕ} (a : Fin 4 → Fin n) (p : Fin 4 × Fin 4) : Cube n :=
  {a p.1, a p.2}

private lemma map_edge {m n : ℕ} (e : Fin m ≃ Fin n) (a : Fin 4 → Fin m)
    (p : Fin 4 × Fin 4) : (edge a p).map e.toEmbedding = edge (e ∘ a) p := by
  simp [edge]

private def Separates {m n : ℕ} (f : Cube m → Cube n) (a : Fin 4 → Fin m) : Prop :=
  ∀ i j : Fin 3, f (edge a (redEdge i)) ≠ f (edge a (blueEdge j))

/-- If distinct endpoint labels force the image of an edge, no nonconstant
identification of vertices preserves the two edge colours. -/
private lemma atom_partition :
    ∀ a : Fin 4 → Fin 4,
      (∀ i j : Fin 3,
        a (redEdge i).1 ≠ a (redEdge i).2 →
        a (blueEdge j).1 ≠ a (blueEdge j).2 →
        edge a (redEdge i) ≠ edge a (blueEdge j)) →
      (∀ i j, a i = a j → i = j) ∨ ∀ i, a i = a 0 := by
  decide +kernel

/-- Three pair images containing a common coordinate lie in one three-element image.
If the third pair has a different colour, the first two pairs must coincide. -/
private lemma label_eq_of_triangle {n : ℕ} {a x y z : Fin n} {t : Cube n} (ht : t.card = 3)
    (hx : x ≠ a) (hy : y ≠ a) (hz : z ≠ a) (hxz : x ≠ z) (hyz : y ≠ z)
    (hxt : {a, x} ⊆ t) (hyt : {a, y} ⊆ t) (hzt : {a, z} ⊆ t) : x = y := by
  by_contra hxy
  have hsub : ({a, x, y, z} : Cube n) ⊆ t := by
    simp only [insert_subset_iff, singleton_subset_iff] at hxt hyt hzt ⊢
    exact ⟨hxt.1, hxt.2, hyt.2, hzt.2⟩
  have hcard : ({a, x, y, z} : Cube n).card = 4 := by
    simp [card_insert_of_notMem, hx.symm, hy.symm, hz.symm, hxy, hxz, hyz]
  have hle := card_le_card hsub
  omega

/-- A wide endomap that separates the two colours is injective.
When the atoms coincide, the two squares based at vertices 1 and 2
impose opposite orders on the images of directions 0 and 3. -/
private lemma wide_injective_of_separates {g : Cube 4 → Cube 4} (hg : Wide g)
    (e : Equiv.Perm (Fin 4)) (hsep : Separates g e) : Function.Injective g := by
  let f := g ∘ symmetry e
  have hf : Cotransverse f := cotransverse_comp hg.1 (symmetry_cotransverse e)
  have hEdge (p : Fin 4 × Fin 4) : f (edge id p) = g (edge e p) :=
    congrArg g (map_edge e id p)
  have hAtom (i : Fin 4) : f {i} = g {e i} := by simp [f, symmetry]
  have hsep' (i j : Fin 3) : f (edge id (redEdge i)) ≠ f (edge id (blueEdge j)) := by
    simpa only [hEdge] using hsep i j
  have hcard (i : Fin 4) : (f ({i} : Cube 4)).card = 1 := by
    rw [card_endomap hf, card_singleton]
  choose a ha using fun i => card_eq_one.mp (hcard i)
  have hPair (p : Fin 4 × Fin 4) (hp : a p.1 ≠ a p.2) : f (edge id p) = edge a p := by
    have hne : p.1 ≠ p.2 := fun h => hp (congrArg a h)
    symm
    apply eq_of_subset_of_card_le
    · have hleft := hf.1.monotone (show {p.1} ⊆ edge id p by simp [edge])
      have hright := hf.1.monotone (show {p.2} ⊆ edge id p by simp [edge])
      rw [ha p.1] at hleft
      rw [ha p.2] at hright
      exact insert_subset (hleft (mem_singleton_self _)) hright
    · rw [card_endomap hf, show (edge id p).card = 2 from card_pair hne,
        show (edge a p).card = 2 from card_pair hp]
  rcases atom_partition a (by
    intro i j hi hj heq
    exact hsep' i j ((hPair _ hi).trans (heq.trans (hPair _ hj).symm))) with hi | hc
  · have hinj : Function.Injective f := injective_of_distinct_atoms hf (fun i j h => by
      change f {i} = f {j} at h
      rw [ha i, ha j, singleton_inj] at h
      exact hi i j h)
    have hinv (x : Cube 4) : symmetry e (symmetry e.symm x) = x := by
      unfold symmetry
      rw [map_map]
      have h : e.symm.toEmbedding.trans e.toEmbedding = Function.Embedding.refl _ := by
        exact Function.Embedding.ext_iff.mpr (fun i => e.apply_symm_apply i)
      rw [h, map_refl]
    intro x y heq
    have hxy : f (symmetry e.symm x) = f (symmetry e.symm y) := by
      simpa only [f, Function.comp_apply, hinv] using heq
    exact map_injective e.symm.toEmbedding (hinj hxy)
  have hextra (p : Fin 4 × Fin 4) (hp : p.1 ≠ p.2) :
      ∃ t, t ≠ a 0 ∧ f (edge id p) = {a 0, t} := by
    have hstep : Step {p.1} (edge id p) :=
      ⟨p.2, by simpa using hp.symm, pair_comm _ _⟩
    obtain ⟨t, hnt, ht⟩ := hf.2 _ _ hstep
    rw [ha p.1, hc p.1] at hnt ht
    exact ⟨t, by simpa using hnt, ht.trans (pair_comm _ _)⟩
  have hredNe : ∀ i : Fin 3, (redEdge i).1 ≠ (redEdge i).2 := by decide
  have hblueNe : ∀ i : Fin 3, (blueEdge i).1 ≠ (blueEdge i).2 := by decide
  choose r hr hr' using fun i => hextra (redEdge i) (hredNe i)
  choose b hb hb' using fun i => hextra (blueEdge i) (hblueNe i)
  have hrb (i j : Fin 3) : r i ≠ b j := by
    intro h
    exact hsep' i j (by rw [hr' i, hb' j, h])
  have inImage {X T : Cube 4} {v : Fin 4} (h : f X = {a 0, v}) (hXT : X ⊆ T) :
      {a 0, v} ⊆ f T := by
    rw [← h]
    exact hf.1.monotone hXT
  have card_three (T : Cube 4) (hT : T.card = 3) : (f T).card = 3 :=
    (card_endomap hf T).trans hT
  have hr01 : r 0 = r 1 :=
    label_eq_of_triangle (card_three {0, 1, 2} (by decide)) (hr 0) (hr 1) (hb 0)
      (hrb 0 0) (hrb 1 0) (inImage (hr' 0) (by decide)) (inImage (hr' 1) (by decide))
      (inImage (hb' 0) (by decide))
  have hr12 : r 1 = r 2 :=
    label_eq_of_triangle (card_three {1, 2, 3} (by decide)) (hr 1) (hr 2) (hb 2)
      (hrb 1 2) (hrb 2 2) (inImage (hr' 1) (by decide)) (inImage (hr' 2) (by decide))
      (inImage (hb' 2) (by decide))
  have hb01 : b 0 = b 1 :=
    label_eq_of_triangle (card_three {0, 2, 3} (by decide)) (hb 0) (hb 1) (hr 2)
      (hrb 2 0).symm (hrb 2 1).symm (inImage (hb' 0) (by decide)) (inImage (hb' 1) (by decide))
      (inImage (hr' 2) (by decide))
  have hb12 : b 1 = b 2 :=
    label_eq_of_triangle (card_three {0, 1, 3} (by decide)) (hb 1) (hb 2) (hr 0)
      (hrb 0 1).symm (hrb 0 2).symm (inImage (hb' 1) (by decide)) (inImage (hb' 2) (by decide))
      (inImage (hr' 0) (by decide))
  have hr20 : r 2 = r 0 := (hr01.trans hr12).symm
  have hb20 : b 2 = b 0 := (hb01.trans hb12).symm
  have hc' (i : Fin 4) : g {e i} = {a 0} := by rw [← hAtom i, ha i, hc i]
  have hg10 : g {e 1, e 0} = {a 0, r 0} := by
    rw [pair_comm (e 1) (e 0)]
    exact (hEdge (redEdge 0)).symm.trans (hr' 0)
  have hg13 : g {e 1, e 3} = {a 0, b 0} := by
    change g (edge e (blueEdge 2)) = {a 0, b 0}
    rw [← hEdge (blueEdge 2), hb' 2, hb20]
  have hg20 : g {e 2, e 0} = {a 0, b 0} := by
    rw [pair_comm (e 2) (e 0)]
    exact (hEdge (blueEdge 0)).symm.trans (hb' 0)
  have hg23 : g {e 2, e 3} = {a 0, r 0} := by
    change g (edge e (redEdge 2)) = {a 0, r 0}
    rw [← hEdge (redEdge 2), hr' 2, hr20]
  have h03 : e 0 ≠ e 3 := e.injective.ne (by decide)
  have h1 := wide_square_compare hg h03 (e.injective.ne (by decide)) (e.injective.ne (by decide))
    (hr 0) (hb 0) (hrb 0 0) (hc' 1) hg10 hg13
  have h2 := wide_square_compare hg h03 (e.injective.ne (by decide)) (e.injective.ne (by decide))
    (hb 0) (hr 0) (hrb 0 0).symm (hc' 2) hg20 hg23
  rcases lt_or_gt_of_ne (hrb 0 0) with h | h
  · exact (lt_asymm h (h2.mp (h1.mpr h))).elim
  · exact (lt_asymm h (h1.mp (h2.mpr h))).elim

private lemma generated_injective_of_separates {m n : ℕ} {f : Cube m → Cube n}
    (hf : Generated f) :
    ∀ (_ : m = 4) (_ : n = 4) (e : Fin 4 ≃ Fin m), Separates f e → Function.Injective f := by
  induction hf with
  | identity => intros; exact fun _ _ h => h
  | @preWide m k n g f hg hf ih =>
    intro hm hn e hs
    have hk : k = 4 := by
      have h₁ := dimension_le hg.1
      have h₂ := generated_dimension_le hf
      omega
    subst m
    subst k
    subst n
    have hsep : Separates g e := fun i j heq => hs i j (congrArg f heq)
    have hid := wide_eq_id hg (wide_injective_of_separates hg e hsep)
    subst g
    exact ih rfl rfl e hs
  | @preSymm m n σ f hf ih =>
    intro hm hn e hs
    have hsep : Separates f (e.trans σ) := by
      intro i j
      have h := hs i j
      simp only [Function.comp_apply, symmetry, map_edge] at h
      exact h
    exact (ih hm hn (e.trans σ) hsep).comp (map_injective σ.toEmbedding)

/-- The coordinate predicates are unions of upward closures, as in the
max-min representation in MathOverflow answer 429941. -/
private def counterexample (x : Cube 4) : Cube 4 :=
  univ.filter fun i =>
    (![decide x.Nonempty, decide (∃ j : Fin 3, edge id (redEdge j) ⊆ x),
      decide (∃ j : Fin 3, edge id (blueEdge j) ⊆ x), decide (x = univ)] : Fin 4 → Bool) i

private lemma counterexample_cotransverse : Cotransverse counterexample := by
  apply cotransverse_of_card (k := 0)
  · change ∀ x y : Cube 4, x ⊆ y → counterexample x ⊆ counterexample y
    decide +kernel
  · decide +kernel

private lemma counterexample_separates : Separates counterexample (Equiv.refl (Fin 4)) := by
  unfold Separates
  decide +kernel

private lemma counterexample_not_injective : ¬ Function.Injective counterexample := by
  intro h
  have e : counterexample {0} = counterexample {1} := by decide
  exact (by decide : ({0} : Cube 4) ≠ {1}) (h e)

end OMA.Mo508907

open OMA.Mo508907 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_508907.main) := by
  intro h
  have hg := h 4 4 counterexample counterexample_cotransverse
  exact counterexample_not_injective
    (generated_injective_of_separates hg rfl rfl _ counterexample_separates)
