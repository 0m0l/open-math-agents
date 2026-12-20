import OMAStatements.S_mo_143710

open OMA.S_mo_143710

namespace OMA.P_mo_143710

open scoped Classical

def toggleEdge {V : Type*} {u v : V} (huv : u ≠ v) (H : SimpleGraph V) : SimpleGraph V where
  Adj a b := if s(a, b) = s(u, v) then ¬ H.Adj a b else H.Adj a b
  symm := ⟨fun a b => by
    simp only [Sym2.eq_swap]
    split_ifs <;> intro h
    · exact fun h' => h h'.symm
    · exact h.symm⟩
  loopless := ⟨fun a => by
    have hne : s(a, a) ≠ s(u, v) := by
      intro h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact huv rfl
    simp [hne, H.loopless.irrefl a]⟩

lemma toggleEdge_involutive {V : Type*} {u v : V} (huv : u ≠ v) :
    Function.Involutive (toggleEdge huv) := by
  intro H
  ext a b
  change (if s(a, b) = s(u, v) then ¬ (if s(a, b) = s(u, v) then ¬ H.Adj a b else H.Adj a b)
    else (if s(a, b) = s(u, v) then ¬ H.Adj a b else H.Adj a b)) ↔ H.Adj a b
  split_ifs <;> simp

lemma neg_one_pow_toggleEdge {V : Type*} [Fintype V] {u v : V} (huv : u ≠ v)
    (H : SimpleGraph V) :
    (-1 : ℤ) ^ (toggleEdge huv H).edgeSet.ncard = - (-1 : ℤ) ^ H.edgeSet.ncard := by
  by_cases hmem : s(u, v) ∈ H.edgeSet
  · have hset : insert s(u, v) (toggleEdge huv H).edgeSet = H.edgeSet := by
      ext e
      induction e using Sym2.ind with | _ a b =>
      simp only [Set.mem_insert_iff, SimpleGraph.mem_edgeSet]
      change s(a, b) = s(u, v) ∨ (if s(a, b) = s(u, v) then ¬ H.Adj a b else H.Adj a b) ↔ H.Adj a b
      by_cases h : s(a, b) = s(u, v)
      · rw [h]
        simp only [true_or, true_iff]
        rw [Sym2.eq_iff] at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hmem
        · have hba : H.Adj b a := hmem
          exact hba.symm
      · simp [h]
    have hnot : s(u, v) ∉ (toggleEdge huv H).edgeSet := by
      rw [SimpleGraph.mem_edgeSet]
      change ¬ (if s(u, v) = s(u, v) then ¬ H.Adj u v else H.Adj u v)
      simp only [ite_true, not_not]
      exact hmem
    rw [← hset, Set.ncard_insert_of_notMem hnot, pow_succ]
    ring
  · have hset : (toggleEdge huv H).edgeSet = insert s(u, v) H.edgeSet := by
      ext e
      induction e using Sym2.ind with | _ a b =>
      simp only [Set.mem_insert_iff, SimpleGraph.mem_edgeSet]
      change (if s(a, b) = s(u, v) then ¬ H.Adj a b else H.Adj a b) ↔ s(a, b) = s(u, v) ∨ H.Adj a b
      by_cases h : s(a, b) = s(u, v)
      · rw [h]
        simp only [ite_true, true_or, iff_true]
        rw [Sym2.eq_iff] at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hmem
        · intro hab
          exact hmem hab.symm
      · simp [h]
    rw [hset, Set.ncard_insert_of_notMem hmem, pow_succ]
    ring

lemma sum_simpleGraph_neg_one_pow_edgeSet {V : Type*} [Fintype V] [Fintype (SimpleGraph V)]
    (hV : 2 ≤ Fintype.card V) :
    ∑ H : SimpleGraph V, (-1 : ℤ) ^ H.edgeSet.ncard = 0 := by
  obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
  have h1 : ∑ H : SimpleGraph V, (-1 : ℤ) ^ H.edgeSet.ncard =
      ∑ H : SimpleGraph V, (-1 : ℤ) ^ (toggleEdge huv H).edgeSet.ncard := by
    refine Fintype.sum_equiv ((toggleEdge_involutive huv).toPerm (toggleEdge huv)) _ _ (fun H => ?_)
    simp [toggleEdge_involutive huv H]
  have h2 : ∑ H : SimpleGraph V, (-1 : ℤ) ^ (toggleEdge huv H).edgeSet.ncard =
      - ∑ H : SimpleGraph V, (-1 : ℤ) ^ H.edgeSet.ncard := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun H _ => neg_one_pow_toggleEdge huv H)
  omega

lemma sum_simpleGraph_subsingleton {V : Type*} [Fintype V] [Fintype (SimpleGraph V)]
    (hV : Fintype.card V ≤ 1) :
    ∑ H : SimpleGraph V, (-1 : ℤ) ^ H.edgeSet.ncard = 1 := by
  haveI : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hV
  have hbot : ∀ H : SimpleGraph V, H = ⊥ := by
    intro H
    ext a b
    simp [Subsingleton.elim a b]
  rw [Finset.sum_eq_single (⊥ : SimpleGraph V)]
  · simp
  · intro H _ hne
    exact False.elim (hne (hbot H))
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ _))

noncomputable def connSum (V : Type*) [Fintype V] : ℤ :=
  ∑ H ∈ (Finset.univ : Finset (SimpleGraph V)).filter SimpleGraph.Connected,
    (-1 : ℤ) ^ H.edgeSet.ncard

lemma connSum_congr {V W : Type*} [Fintype V] [Fintype W] (e : V ≃ W) :
    connSum V = connSum W := by
  unfold connSum
  let mapG : SimpleGraph V → SimpleGraph W := fun H => H.comap e.symm
  let invG : SimpleGraph W → SimpleGraph V := fun H => H.comap e
  refine Finset.sum_nbij mapG ?_ ?_ ?_ ?_
  · intro H hH
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hH ⊢
    let iso : H ≃g mapG H :=
      { toEquiv := e
        map_rel_iff' := by intro a b; simp [mapG] }
    exact iso.connected_iff.mp hH
  · intro H₁ _ H₂ _ hEq
    ext a b
    have := congrArg (fun G : SimpleGraph W => G.Adj (e a) (e b)) hEq
    simpa [mapG] using this
  · intro K hK
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hK
    refine ⟨invG K, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      let iso : invG K ≃g K :=
        { toEquiv := e
          map_rel_iff' := by intro a b; simp [invG] }
      exact iso.connected_iff.mpr hK
    · ext a b
      simp [mapG, invG]
  · intro H _
    have hset : (mapG H).edgeSet = Sym2.map e '' H.edgeSet := by
      ext x
      induction x using Sym2.ind with | _ a b =>
      simp only [SimpleGraph.mem_edgeSet, Set.mem_image, mapG, SimpleGraph.comap_adj]
      constructor
      · intro h
        exact ⟨s(e.symm a, e.symm b), h, by simp⟩
      · rintro ⟨y, hy, hyx⟩
        induction y using Sym2.ind with | _ c d =>
        rw [Sym2.map_pair_eq, Sym2.eq_iff] at hyx
        rcases hyx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simpa using hy
        · simpa using hy.symm
    rw [hset, Set.ncard_image_of_injective _ (Sym2.map.injective e.injective)]

lemma connSum_card_one {V : Type*} [Fintype V] (hV : Fintype.card V = 1) : connSum V = 1 := by
  unfold connSum
  haveI : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  haveI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hbot : ∀ H : SimpleGraph V, H = ⊥ := by
    intro H
    ext a b
    simp [Subsingleton.elim a b]
  rw [Finset.sum_eq_single (⊥ : SimpleGraph V)]
  · simp
  · intro H _ hne
    exact False.elim (hne (hbot H))
  · intro hnot
    exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      SimpleGraph.Connected.mk SimpleGraph.Preconnected.of_subsingleton⟩))

lemma connSum_fin_one : connSum (Fin 1) = 1 :=
  connSum_card_one (Fintype.card_fin 1)

noncomputable def compSet {V : Type*} [Fintype V] (v₀ : V) (H : SimpleGraph V) : Finset V :=
  Finset.univ.filter (fun w => H.Reachable v₀ w)

def combineGraph {V : Type*} (S : Finset V)
    (H₁ : SimpleGraph {x : V // x ∈ S})
    (H₂ : SimpleGraph {x : V // x ∉ S}) : SimpleGraph V where
  Adj a b :=
    (∃ (ha : a ∈ S) (hb : b ∈ S), H₁.Adj ⟨a, ha⟩ ⟨b, hb⟩) ∨
    (∃ (ha : a ∉ S) (hb : b ∉ S), H₂.Adj ⟨a, ha⟩ ⟨b, hb⟩)
  symm := ⟨fun a b => by
    rintro (⟨ha, hb, h⟩ | ⟨ha, hb, h⟩)
    · exact Or.inl ⟨hb, ha, h.symm⟩
    · exact Or.inr ⟨hb, ha, h.symm⟩⟩
  loopless := ⟨fun a => by
    rintro (⟨ha, _, h⟩ | ⟨ha, _, h⟩)
    · exact H₁.loopless.irrefl ⟨a, ha⟩ h
    · exact H₂.loopless.irrefl ⟨a, ha⟩ h⟩

lemma combineGraph_edgeSet {V : Type*} [Fintype V] (S : Finset V)
    (H₁ : SimpleGraph {x : V // x ∈ S})
    (H₂ : SimpleGraph {x : V // x ∉ S}) :
    (combineGraph S H₁ H₂).edgeSet =
      (Sym2.map Subtype.val '' H₁.edgeSet) ∪ (Sym2.map Subtype.val '' H₂.edgeSet) := by
  ext e
  induction e using Sym2.ind with | _ a b =>
  simp only [SimpleGraph.mem_edgeSet, Set.mem_union, Set.mem_image]
  constructor
  · rintro (⟨ha, hb, h⟩ | ⟨ha, hb, h⟩)
    · left
      exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), h, rfl⟩
    · right
      exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), h, rfl⟩
  · rintro (⟨y, hy, hyx⟩ | ⟨y, hy, hyx⟩)
    · induction y using Sym2.ind with | _ c d =>
      rw [Sym2.map_pair_eq, Sym2.eq_iff] at hyx
      rcases hyx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨c.2, d.2, hy⟩
      · exact Or.inl ⟨d.2, c.2, hy.symm⟩
    · induction y using Sym2.ind with | _ c d =>
      rw [Sym2.map_pair_eq, Sym2.eq_iff] at hyx
      rcases hyx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr ⟨c.2, d.2, hy⟩
      · exact Or.inr ⟨d.2, c.2, hy.symm⟩

lemma combineGraph_edgeSet_ncard {V : Type*} [Fintype V] (S : Finset V)
    (H₁ : SimpleGraph {x : V // x ∈ S})
    (H₂ : SimpleGraph {x : V // x ∉ S}) :
    (combineGraph S H₁ H₂).edgeSet.ncard = H₁.edgeSet.ncard + H₂.edgeSet.ncard := by
  rw [combineGraph_edgeSet]
  have hdisj : Disjoint (Sym2.map (Subtype.val : {x : V // x ∈ S} → V) '' H₁.edgeSet)
      (Sym2.map (Subtype.val : {x : V // x ∉ S} → V) '' H₂.edgeSet) := by
    rw [Set.disjoint_left]
    rintro e ⟨y₁, _, rfl⟩ ⟨y₂, _, hEq⟩
    induction y₁ using Sym2.ind with | _ a₁ b₁ =>
    induction y₂ using Sym2.ind with | _ a₂ b₂ =>
    rw [Sym2.map_pair_eq, Sym2.map_pair_eq, Sym2.eq_iff] at hEq
    rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact a₂.2 (h1 ▸ a₁.2)
    · exact a₂.2 (h1 ▸ b₁.2)
  rw [Set.ncard_union_eq hdisj,
    Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
    Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]

lemma walk_stays_in_S {V : Type*} {S : Finset V} {H : SimpleGraph V}
    (hno : ∀ u ∈ S, ∀ w ∉ S, ¬ H.Adj u w) {a b : V} (p : H.Walk a b) (ha : a ∈ S) :
    b ∈ S := by
  induction p with
  | nil => exact ha
  | @cons u v w huv p ih =>
    have hv : v ∈ S := by
      by_contra hv'
      exact hno u ha v hv' huv
    exact ih hv

lemma lift_walk_to_S {V : Type*} {S : Finset V} {H : SimpleGraph V}
    (hno : ∀ u ∈ S, ∀ w ∉ S, ¬ H.Adj u w) {a b : V} (p : H.Walk a b) (ha : a ∈ S) (hb : b ∈ S) :
    (H.induce (S : Set V)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons u v w huv p ih =>
    have hv : v ∈ S := by
      by_contra hv'
      exact hno u ha v hv' huv
    have hstep : (H.induce (S : Set V)).Adj ⟨u, ha⟩ ⟨v, hv⟩ := huv
    exact hstep.reachable.trans (ih hv hb)

lemma compSet_combineGraph {V : Type*} [Fintype V] {v₀ : V} {S : Finset V} (hv₀ : v₀ ∈ S)
    {H₁ : SimpleGraph {x : V // x ∈ S}} (hH₁ : H₁.Connected)
    (H₂ : SimpleGraph {x : V // x ∉ S}) :
    compSet v₀ (combineGraph S H₁ H₂) = S := by
  ext w
  simp only [compSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p⟩
    refine walk_stays_in_S ?_ p hv₀
    intro u hu x hx hux
    rcases hux with ⟨_, hx', _⟩ | ⟨hu', _, _⟩
    · exact hx hx'
    · exact hu' hu
  · intro hw
    obtain ⟨p⟩ := hH₁.preconnected ⟨v₀, hv₀⟩ ⟨w, hw⟩
    refine ⟨p.map ⟨Subtype.val, ?_⟩⟩
    intro a b hab
    exact Or.inl ⟨a.2, b.2, hab⟩

lemma fiber_sum_eq {V : Type*} [Fintype V] (v₀ : V) (S : Finset V) (hv₀ : v₀ ∈ S) :
    ∑ H ∈ (Finset.univ : Finset (SimpleGraph V)).filter (fun H => compSet v₀ H = S),
      (-1 : ℤ) ^ H.edgeSet.ncard =
    connSum {x : V // x ∈ S} *
      ∑ H₂ : SimpleGraph {x : V // x ∉ S}, (-1 : ℤ) ^ H₂.edgeSet.ncard := by
  unfold connSum
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_nbij (fun p => combineGraph S p.1 p.2) ?_ ?_ ?_ ?_
  · rintro ⟨H₁, H₂⟩ hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact compSet_combineGraph hv₀ hp H₂
  · rintro ⟨H₁, H₂⟩ _ ⟨H₁', H₂'⟩ _ hEq
    ext a b
    · have := congrArg (fun G : SimpleGraph V => G.Adj a.1 b.1) hEq
      change ((∃ (ha : a.1 ∈ S) (hb : b.1 ∈ S), H₁.Adj ⟨a.1, ha⟩ ⟨b.1, hb⟩) ∨
        (∃ (ha : a.1 ∉ S) (hb : b.1 ∉ S), H₂.Adj ⟨a.1, ha⟩ ⟨b.1, hb⟩)) =
        ((∃ (ha : a.1 ∈ S) (hb : b.1 ∈ S), H₁'.Adj ⟨a.1, ha⟩ ⟨b.1, hb⟩) ∨
        (∃ (ha : a.1 ∉ S) (hb : b.1 ∉ S), H₂'.Adj ⟨a.1, ha⟩ ⟨b.1, hb⟩)) at this
      have ha := a.2
      have hb := b.2
      simpa [ha, hb] using this
    · have := congrArg (fun G : SimpleGraph V => G.Adj a.1 b.1) hEq
      change ((∃ (ha : a.1 ∈ S) (hb : b.1 ∈ S), H₁.Adj ⟨a.1, ha⟩ ⟨b.1, hb⟩) ∨
        (∃ (ha : a.1 ∉ S) (hb : b.1 ∉ S), H₂.Adj ⟨a.1, ha⟩ ⟨b.1, hb⟩)) =
        ((∃ (ha : a.1 ∈ S) (hb : b.1 ∈ S), H₁'.Adj ⟨a.1, ha⟩ ⟨b.1, hb⟩) ∨
        (∃ (ha : a.1 ∉ S) (hb : b.1 ∉ S), H₂'.Adj ⟨a.1, ha⟩ ⟨b.1, hb⟩)) at this
      have ha := a.2
      have hb := b.2
      simpa [ha, hb] using this
  · intro H hH
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hH
    have hno : ∀ u ∈ S, ∀ w ∉ S, ¬ H.Adj u w := by
      intro u hu w hw huw
      have hu' : H.Reachable v₀ u := by
        rw [← hH] at hu
        simp only [compSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        exact hu
      have hw' : w ∈ compSet v₀ H := by
        simp only [compSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hu'.trans huw.reachable
      rw [hH] at hw'
      exact hw hw'
    let H₁ : SimpleGraph {x : V // x ∈ S} := H.induce (S : Set V)
    let H₂ : SimpleGraph {x : V // x ∉ S} := H.induce {x : V | x ∉ S}
    refine ⟨(H₁, H₂), ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
        true_and, and_true]
      haveI : Nonempty {x : V // x ∈ S} := ⟨⟨v₀, hv₀⟩⟩
      refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => ?_⟩
      have ha' : H.Reachable v₀ a := by
        rw [← hH] at ha
        simpa [compSet] using ha
      have hb' : H.Reachable v₀ b := by
        rw [← hH] at hb
        simpa [compSet] using hb
      obtain ⟨p⟩ := ha'.symm.trans hb'
      exact lift_walk_to_S hno p ha hb
    · ext a b
      change ((∃ (ha : a ∈ S) (hb : b ∈ S), H.Adj a b) ∨
        (∃ (ha : a ∉ S) (hb : b ∉ S), H.Adj a b)) ↔ H.Adj a b
      constructor
      · rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> exact h
      · intro hab
        by_cases ha : a ∈ S
        · by_cases hb : b ∈ S
          · exact Or.inl ⟨ha, hb, hab⟩
          · exact False.elim (hno a ha b hb hab)
        · by_cases hb : b ∈ S
          · exact False.elim (hno b hb a ha hab.symm)
          · exact Or.inr ⟨ha, hb, hab⟩
  · rintro ⟨H₁, H₂⟩ _
    rw [combineGraph_edgeSet_ncard, pow_add]

lemma connSum_card_succ_succ {V : Type*} [Fintype V] (m : ℕ) (hVcard : Fintype.card V = m + 2) :
    connSum V = - ((m + 1 : ℤ)) * connSum (Fin (m + 1)) := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v₀⟩ := hne
  have hzero : ∑ H : SimpleGraph V, (-1 : ℤ) ^ H.edgeSet.ncard = 0 :=
    sum_simpleGraph_neg_one_pow_edgeSet (by omega)
  have hpart : ∑ H : SimpleGraph V, (-1 : ℤ) ^ H.edgeSet.ncard =
      ∑ S ∈ (Finset.univ : Finset (Finset V)).filter (v₀ ∈ ·),
        ∑ H ∈ (Finset.univ : Finset (SimpleGraph V)).filter (fun H => compSet v₀ H = S),
          (-1 : ℤ) ^ H.edgeSet.ncard := by
    symm
    refine Finset.sum_fiberwise_of_maps_to ?_ _
    intro H _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl v₀⟩⟩
  rw [hpart] at hzero
  have hterm : ∀ S ∈ (Finset.univ : Finset (Finset V)).filter (v₀ ∈ ·),
      ∑ H ∈ (Finset.univ : Finset (SimpleGraph V)).filter (fun H => compSet v₀ H = S),
        (-1 : ℤ) ^ H.edgeSet.ncard =
      if (Sᶜ : Finset V).card ≤ 1 then connSum {x : V // x ∈ S} else 0 := by
    intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    rw [fiber_sum_eq v₀ S hS]
    have hcard : Fintype.card {x : V // x ∉ S} = (Sᶜ : Finset V).card := by
      rw [Fintype.card_subtype]
      congr 1
      ext x
      simp
    split_ifs with hle
    · rw [sum_simpleGraph_subsingleton (V := {x : V // x ∉ S}) (by omega), mul_one]
    · rw [sum_simpleGraph_neg_one_pow_edgeSet (V := {x : V // x ∉ S}) (by omega), mul_zero]
  rw [Finset.sum_congr rfl hterm] at hzero
  rw [← Finset.sum_filter] at hzero
  let A : Finset (Finset V) :=
    ((Finset.univ : Finset (Finset V)).filter (v₀ ∈ ·)).filter
      (fun S => (Sᶜ : Finset V).card ≤ 1)
  have hA : A = insert Finset.univ
      ((Finset.univ.erase v₀).image (fun w => Finset.univ.erase w)) := by
    ext S
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨hv₀S, hle⟩
      by_cases h0 : (Sᶜ : Finset V).card = 0
      · left
        have hce : Sᶜ = ∅ := Finset.card_eq_zero.mp h0
        ext x
        simp only [Finset.mem_univ, iff_true]
        by_contra hx
        have : x ∈ Sᶜ := Finset.mem_compl.mpr hx
        rw [hce] at this
        exact Finset.notMem_empty x this
      · right
        have h1 : (Sᶜ : Finset V).card = 1 := by omega
        obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
        refine ⟨w, ⟨?_, trivial⟩, ?_⟩
        · rintro rfl
          have : w ∈ Sᶜ := by rw [hw]; simp
          exact Finset.mem_compl.mp this hv₀S
        · ext x
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          constructor
          · intro hxw
            by_contra hx
            have : x ∈ Sᶜ := Finset.mem_compl.mpr hx
            rw [hw, Finset.mem_singleton] at this
            exact hxw this
          · intro hx hxw
            subst hxw
            have : x ∈ Sᶜ := by rw [hw]; simp
            exact Finset.mem_compl.mp this hx
    · rintro (rfl | ⟨w, ⟨hwv, _⟩, rfl⟩)
      · simp
      · refine ⟨Finset.mem_erase.mpr ⟨hwv.symm, Finset.mem_univ _⟩, ?_⟩
        have hc : (Finset.univ.erase w : Finset V)ᶜ = {w} := by
          ext x
          simp
        rw [hc]
        simp
  change ∑ S ∈ A, connSum {x : V // x ∈ S} = 0 at hzero
  rw [hA] at hzero
  have hnotmem : (Finset.univ : Finset V) ∉
      (Finset.univ.erase v₀).image (fun w => Finset.univ.erase w) := by
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, not_exists, not_and]
    intro w _ hEq
    have := Finset.notMem_erase w (Finset.univ : Finset V)
    rw [hEq] at this
    exact this (Finset.mem_univ w)
  rw [Finset.sum_insert hnotmem] at hzero
  have huniv : connSum {x : V // x ∈ (Finset.univ : Finset V)} = connSum V :=
    connSum_congr (Equiv.subtypeUnivEquiv (fun _ => Finset.mem_univ _))
  have hinj : Set.InjOn (fun w : V => (Finset.univ : Finset V).erase w)
      (Finset.univ.erase v₀ : Set V) := by
    intro w₁ _ w₂ _ hEq
    dsimp only at hEq
    by_contra hne
    have hmem : w₁ ∈ (Finset.univ : Finset V).erase w₂ :=
      Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
    rw [← hEq] at hmem
    exact Finset.notMem_erase w₁ _ hmem
  rw [huniv, Finset.sum_image hinj] at hzero
  have herase : ∀ w ∈ (Finset.univ : Finset V).erase v₀,
      connSum {x : V // x ∈ (Finset.univ : Finset V).erase w} =
      connSum (Fin (m + 1)) := by
    intro w _
    have hc : Fintype.card {x : V // x ∈ (Finset.univ : Finset V).erase w} = m + 1 := by
      rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, hVcard]
      omega
    exact connSum_congr (Fintype.equivFinOfCardEq hc)
  rw [Finset.sum_congr rfl herase, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, hVcard] at hzero
  have hsub : m + 2 - 1 = m + 1 := by omega
  rw [hsub] at hzero
  simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hzero
  linarith

lemma connSum_fin_succ (m : ℕ) :
    connSum (Fin (m + 1)) = (-1 : ℤ) ^ m * (m.factorial : ℤ) := by
  induction m with
  | zero =>
    simpa using connSum_fin_one
  | succ m ih =>
    rw [connSum_card_succ_succ m (Fintype.card_fin (m + 2)), ih, Nat.factorial_succ]
    push_cast
    rw [pow_succ]
    ring

def subgraphOfSimpleGraph {V : Type*} (S : Finset V)
    (H : SimpleGraph {x : V // x ∈ S}) : (⊤ : SimpleGraph V).Subgraph where
  verts := (S : Set V)
  Adj a b := ∃ (ha : a ∈ S) (hb : b ∈ S), H.Adj ⟨a, ha⟩ ⟨b, hb⟩
  adj_sub := by
    rintro a b ⟨ha, hb, hab⟩
    change a ≠ b
    intro h
    subst h
    exact H.loopless.irrefl ⟨a, ha⟩ hab
  edge_vert := by
    rintro a b ⟨ha, _, _⟩
    exact ha
  symm := ⟨fun a b => by
    rintro ⟨ha, hb, hab⟩
    exact ⟨hb, ha, hab.symm⟩⟩

lemma subgraphOfSimpleGraph_connected_iff {V : Type*} (S : Finset V)
    (H : SimpleGraph {x : V // x ∈ S}) :
    (subgraphOfSimpleGraph S H).Connected ↔ H.Connected := by
  rw [SimpleGraph.Subgraph.connected_iff']
  let iso : (subgraphOfSimpleGraph S H).coe ≃g H :=
    { toEquiv := Equiv.refl _
      map_rel_iff' := by
        intro a b
        change H.Adj a b ↔ (∃ (ha : a.1 ∈ S) (hb : b.1 ∈ S), H.Adj ⟨a.1, ha⟩ ⟨b.1, hb⟩)
        constructor
        · intro h; exact ⟨a.2, b.2, h⟩
        · rintro ⟨_, _, h⟩; exact h }
  exact iso.connected_iff

lemma subgraphOfSimpleGraph_edgeSet_ncard {V : Type*} [Fintype V] (S : Finset V)
    (H : SimpleGraph {x : V // x ∈ S}) :
    (subgraphOfSimpleGraph S H).edgeSet.ncard = H.edgeSet.ncard := by
  have hset : (subgraphOfSimpleGraph S H).edgeSet = Sym2.map Subtype.val '' H.edgeSet := by
    ext e
    induction e using Sym2.ind with | _ a b =>
    simp only [SimpleGraph.Subgraph.mem_edgeSet, Set.mem_image, SimpleGraph.mem_edgeSet]
    change (∃ (ha : a ∈ S) (hb : b ∈ S), H.Adj ⟨a, ha⟩ ⟨b, hb⟩) ↔
      ∃ y, y ∈ H.edgeSet ∧ Sym2.map Subtype.val y = s(a, b)
    constructor
    · rintro ⟨ha, hb, hab⟩
      exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), hab, rfl⟩
    · rintro ⟨y, hy, hyx⟩
      induction y using Sym2.ind with | _ c d =>
      rw [Sym2.map_pair_eq, Sym2.eq_iff] at hyx
      rcases hyx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨c.2, d.2, hy⟩
      · exact ⟨d.2, c.2, hy.symm⟩
  rw [hset, Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]

lemma subgraph_fiber_sum {V : Type*} [Fintype V] (S : Finset V) (k : ℕ) :
    ∑ C ∈ (Finset.univ : Finset (⊤ : SimpleGraph V).Subgraph).filter
        (fun C => C.Connected ∧ C.verts = (S : Set V)),
      ((C.verts.ncard : ℤ) ^ k * (-1 : ℤ) ^ C.edgeSet.ncard) =
    (S.card : ℤ) ^ k * connSum {x : V // x ∈ S} := by
  unfold connSum
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_nbij (subgraphOfSimpleGraph S) ?_ ?_ ?_ ?_
  · intro H hH
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hH ⊢
    exact ⟨(subgraphOfSimpleGraph_connected_iff S H).mpr hH, rfl⟩
  · intro H₁ _ H₂ _ hEq
    ext a b
    have := congrArg (fun C : (⊤ : SimpleGraph V).Subgraph => C.Adj a.1 b.1) hEq
    change (∃ (ha : a.1 ∈ S) (hb : b.1 ∈ S), H₁.Adj ⟨a.1, ha⟩ ⟨b.1, hb⟩) =
      (∃ (ha : a.1 ∈ S) (hb : b.1 ∈ S), H₂.Adj ⟨a.1, ha⟩ ⟨b.1, hb⟩) at this
    have ha := a.2
    have hb := b.2
    simpa [ha, hb] using this
  · intro C hC
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hC
    obtain ⟨hconn, hverts⟩ := hC
    let H : SimpleGraph {x : V // x ∈ S} :=
      { Adj := fun a b => C.Adj a.1 b.1
        symm := ⟨fun _ _ h => C.adj_symm h⟩
        loopless := ⟨fun a h => (C.adj_sub h) rfl⟩ }
    refine ⟨H, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← subgraphOfSimpleGraph_connected_iff S H]
      have hEq : subgraphOfSimpleGraph S H = C := by
        ext a
        · simp [subgraphOfSimpleGraph, hverts]
        · rename_i b
          change (∃ (ha : a ∈ S) (hb : b ∈ S), C.Adj a b) ↔ C.Adj a b
          constructor
          · rintro ⟨_, _, h⟩; exact h
          · intro h
            have ha : a ∈ S := by
              have := C.edge_vert h
              rw [hverts] at this
              exact this
            have hb : b ∈ S := by
              have := C.edge_vert (C.adj_symm h)
              rw [hverts] at this
              exact this
            exact ⟨ha, hb, h⟩
      rw [hEq]
      exact hconn
    · ext a
      · simp [subgraphOfSimpleGraph, hverts]
      · rename_i b
        change (∃ (ha : a ∈ S) (hb : b ∈ S), C.Adj a b) ↔ C.Adj a b
        constructor
        · rintro ⟨_, _, h⟩; exact h
        · intro h
          have ha : a ∈ S := by
            have := C.edge_vert h
            rw [hverts] at this
            exact this
          have hb : b ∈ S := by
            have := C.edge_vert (C.adj_symm h)
            rw [hverts] at this
            exact this
          exact ⟨ha, hb, h⟩
  · intro H _
    rw [subgraphOfSimpleGraph_edgeSet_ncard]
    change (S.card : ℤ) ^ k * (-1 : ℤ) ^ H.edgeSet.ncard =
      (((S : Set V).ncard : ℤ) ^ k * (-1 : ℤ) ^ H.edgeSet.ncard)
    rw [Set.ncard_coe_finset]

lemma covers_top_iff {V : Type*} [Fintype V] (S : Finset V) :
    (∀ e ∈ (⊤ : SimpleGraph V).edgeSet, ∃ v ∈ e, v ∈ (S : Set V)) ↔
      S = Finset.univ ∨ ∃ w : V, S = Finset.univ.erase w := by
  constructor
  · intro h
    by_cases hU : S = Finset.univ
    · exact Or.inl hU
    · right
      have hne : ∃ w : V, w ∉ S := by
        by_contra hall
        push_neg at hall
        exact hU (Finset.eq_univ_of_forall hall)
      obtain ⟨w, hw⟩ := hne
      refine ⟨w, ?_⟩
      ext u
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · intro hu huw
        subst huw
        exact hw hu
      · intro huw
        obtain ⟨v, hv, hvS⟩ := h s(u, w) huw
        rw [Sym2.mem_iff] at hv
        rcases hv with rfl | rfl
        · exact hvS
        · exact False.elim (hw hvS)
  · rintro (rfl | ⟨w, rfl⟩) e he
    · induction e using Sym2.ind with | _ a b =>
      exact ⟨a, by simp, by simp⟩
    · induction e using Sym2.ind with | _ a b =>
      have hab : a ≠ b := he
      by_cases haw : a = w
      · subst haw
        exact ⟨b, by simp, Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩⟩
      · exact ⟨a, by simp, Finset.mem_erase.mpr ⟨haw, Finset.mem_univ _⟩⟩

lemma f_top_card {V : Type} [Fintype V] (m k : ℕ) (hVcard : Fintype.card V = m + 2) :
    f (⊤ : SimpleGraph V) (k + 1) =
      ((m + 2).factorial : ℤ) * (((m + 2 : ℕ) : ℤ) ^ k - (((m + 2 : ℕ) : ℤ) - 1) ^ k) := by
  unfold f
  let P : (⊤ : SimpleGraph V).Subgraph → Prop :=
    fun C => C.Connected ∧ ∀ e ∈ (⊤ : SimpleGraph V).edgeSet, ∃ v ∈ e, v ∈ C.verts
  let T : Finset (Finset V) :=
    insert Finset.univ (Finset.univ.image (fun w : V => Finset.univ.erase w))
  have hpart :
      ∑ C ∈ (Finset.univ : Finset (⊤ : SimpleGraph V).Subgraph).filter P,
        ((C.verts.ncard : ℤ) ^ (k + 1) * (-1 : ℤ) ^ C.edgeSet.ncard) =
      ∑ S ∈ T,
        ∑ C ∈ ((Finset.univ : Finset (⊤ : SimpleGraph V).Subgraph).filter P).filter
            (fun C => C.verts.toFinset = S),
          ((C.verts.ncard : ℤ) ^ (k + 1) * (-1 : ℤ) ^ C.edgeSet.ncard) := by
    symm
    refine Finset.sum_fiberwise_of_maps_to ?_ _
    intro C hC
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at hC
    have hcov : ∀ e ∈ (⊤ : SimpleGraph V).edgeSet,
        ∃ v ∈ e, v ∈ (C.verts.toFinset : Set V) := by
      simpa using hC.2
    rw [covers_top_iff] at hcov
    simp only [T, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
    rcases hcov with h1 | ⟨w, h2⟩
    · exact Or.inl h1
    · exact Or.inr ⟨w, h2.symm⟩
  trans (-1 : ℤ) ^ (Fintype.card V + 1) *
      ∑ C ∈ (Finset.univ : Finset (⊤ : SimpleGraph V).Subgraph).filter P,
        ((C.verts.ncard : ℤ) ^ (k + 1) * (-1 : ℤ) ^ C.edgeSet.ncard)
  · refine congrArg ((-1 : ℤ) ^ (Fintype.card V + 1) * ·) ?_
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext C
    simp [P]
  rw [hpart]
  have hfiber : ∀ S ∈ T,
      ∑ C ∈ ((Finset.univ : Finset (⊤ : SimpleGraph V).Subgraph).filter P).filter
          (fun C => C.verts.toFinset = S),
        ((C.verts.ncard : ℤ) ^ (k + 1) * (-1 : ℤ) ^ C.edgeSet.ncard) =
      (S.card : ℤ) ^ (k + 1) * connSum {x : V // x ∈ S} := by
    intro S hS
    have hScov : ∀ e ∈ (⊤ : SimpleGraph V).edgeSet,
        ∃ v ∈ e, v ∈ (S : Set V) := by
      rw [covers_top_iff]
      simp only [T, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hS
      rcases hS with h1 | ⟨w, h2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨w, h2.symm⟩
    rw [← subgraph_fiber_sum S (k + 1)]
    congr 1
    ext C
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, P]
    constructor
    · rintro ⟨⟨hconn, _⟩, htoF⟩
      refine ⟨hconn, ?_⟩
      rw [← htoF]
      simp
    · rintro ⟨hconn, hverts⟩
      refine ⟨⟨hconn, ?_⟩, ?_⟩
      · rw [hverts]
        exact hScov
      · ext x
        simp [hverts]
  rw [Finset.sum_congr rfl hfiber]
  have hnotmem : (Finset.univ : Finset V) ∉
      Finset.univ.image (fun w : V => (Finset.univ : Finset V).erase w) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro w hEq
    have := Finset.notMem_erase w (Finset.univ : Finset V)
    rw [hEq] at this
    exact this (Finset.mem_univ w)
  have hinj : Set.InjOn (fun w : V => (Finset.univ : Finset V).erase w)
      ((Finset.univ : Finset V) : Set V) := by
    intro w₁ _ w₂ _ hEq
    dsimp only at hEq
    by_contra hne
    have hmem : w₁ ∈ (Finset.univ : Finset V).erase w₂ :=
      Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
    rw [← hEq] at hmem
    exact Finset.notMem_erase w₁ _ hmem
  dsimp only [T]
  rw [Finset.sum_insert hnotmem, Finset.sum_image hinj]
  have huniv_c : connSum {x : V // x ∈ (Finset.univ : Finset V)} = connSum (Fin (m + 2)) := by
    rw [connSum_congr (Equiv.subtypeUnivEquiv (fun _ => Finset.mem_univ _)),
      connSum_congr (Fintype.equivFinOfCardEq hVcard)]
  have herase_term : ∀ w ∈ (Finset.univ : Finset V),
      (((Finset.univ : Finset V).erase w).card : ℤ) ^ (k + 1) *
        connSum {x : V // x ∈ (Finset.univ : Finset V).erase w} =
      ((m + 1 : ℤ)) ^ (k + 1) * connSum (Fin (m + 1)) := by
    intro w _
    have hc : Fintype.card {x : V // x ∈ (Finset.univ : Finset V).erase w} = m + 1 := by
      rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, hVcard]
      omega
    rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, hVcard,
      connSum_congr (Fintype.equivFinOfCardEq hc)]
    simp
  rw [huniv_c, Finset.sum_congr rfl herase_term, Finset.sum_const, Finset.card_univ,
    hVcard, connSum_fin_succ (m + 1), connSum_fin_succ m]
  simp only [nsmul_eq_mul]
  have hsign1 : (-1 : ℤ) ^ (m + 2 + 1) * (-1 : ℤ) ^ (m + 1) = 1 := by
    rw [← pow_add]
    have : m + 2 + 1 + (m + 1) = 2 * (m + 2) := by omega
    rw [this, pow_mul]
    norm_num
  have hsign2 : (-1 : ℤ) ^ (m + 2 + 1) * (-1 : ℤ) ^ m = -1 := by
    rw [← pow_add]
    have : m + 2 + 1 + m = 2 * (m + 1) + 1 := by omega
    rw [this, pow_succ, pow_mul]
    norm_num
  have hfac2 : ((m + 2).factorial : ℤ) = (m + 2 : ℤ) * ((m + 1).factorial : ℤ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hfac1 : ((m + 1).factorial : ℤ) = (m + 1 : ℤ) * (m.factorial : ℤ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  push_cast
  calc
    (-1 : ℤ) ^ (m + 2 + 1) *
        (((m : ℤ) + 2) ^ (k + 1) * ((-1 : ℤ) ^ (m + 1) * ((m + 1).factorial : ℤ)) +
          ((m : ℤ) + 2) * (((m : ℤ) + 1) ^ (k + 1) * ((-1 : ℤ) ^ m * (m.factorial : ℤ))))
      = ((-1 : ℤ) ^ (m + 2 + 1) * (-1 : ℤ) ^ (m + 1)) *
          (((m : ℤ) + 2) * ((m + 1).factorial : ℤ)) * ((m : ℤ) + 2) ^ k +
        ((-1 : ℤ) ^ (m + 2 + 1) * (-1 : ℤ) ^ m) *
          (((m : ℤ) + 2) * (((m : ℤ) + 1) * (m.factorial : ℤ))) * ((m : ℤ) + 1) ^ k := by
        rw [pow_succ ((m : ℤ) + 2) k, pow_succ ((m : ℤ) + 1) k]
        ring
    _ = 1 * ((m + 2).factorial : ℤ) * ((m : ℤ) + 2) ^ k +
        (-1) * ((m + 2).factorial : ℤ) * ((m : ℤ) + 1) ^ k := by
        rw [hsign1, hsign2, ← hfac1, ← hfac2]
    _ = ((m + 2).factorial : ℤ) * (((m : ℤ) + 2) ^ k - ((m : ℤ) + 2 - 1) ^ k) := by
        have hsub : (m : ℤ) + 2 - 1 = (m : ℤ) + 1 := by ring
        rw [hsub]
        ring

lemma main_proof (n k : ℕ) (hn : 2 ≤ n) :
    f (⊤ : SimpleGraph (Fin n)) (k + 1) =
      (n.factorial : ℤ) * ((n : ℤ) ^ k - ((n : ℤ) - 1) ^ k) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  exact f_top_card (V := Fin (m + 2)) m k (Fintype.card_fin (m + 2))

end OMA.P_mo_143710

theorem OMA.solution : type_of% @OMA.S_mo_143710.main := by
  exact OMA.P_mo_143710.main_proof
