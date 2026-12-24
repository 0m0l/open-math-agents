import OMAReductions.R_opg_does_the_symmetric_chromatic_function_distinguish_trees_R1

/-!
Recover the unsigned distribution of spanning forests by component partition.
Fix a set of labels and average over all bijections to the vertices. For a
partition of the labels, the proper assignments are counted by excluding
each edge internal to a block. The resulting signed sum is a cumulative
sum on the refinement order. Inversion isolates an exact partition, and
the forest edge count removes the sign. The reconstruction questions
below use only edge subsets and connectivity, with no coloring data.
-/

namespace OMA.R_opg_does_the_symmetric_chromatic_function_distinguish_trees_R1_H2_R2

open SimpleGraph Finset
open OMA.S_opg_does_the_symmetric_chromatic_function_distinguish_trees
open scoped Classical

noncomputable section

variable {I V W : Type} [Fintype I] [Fintype V] [Fintype W]

private def hist (b : I → ℕ) : ℕ →₀ ℕ :=
  Finsupp.ofSupportFinite (fun i => (univ.filter fun x => b x = i).card) (by
    apply (Set.finite_range b).subset
    intro i hi
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero hi)
    exact ⟨x,(mem_filter.mp hx).2⟩)

private def Col (G : SimpleGraph V) (d : ℕ →₀ ℕ) :=
  {f : V → ℕ // (∀ u v, G.Adj u v → f u ≠ f v) ∧
    ∀ i : ℕ, (univ.filter fun v => f v = i).card = d i}

private instance colFinite (G : SimpleGraph V) (d : ℕ →₀ ℕ) : Finite (Col G d) := by
  let g : Col G d → V → ↥d.support := fun f v => ⟨f.val v, by
    apply Finsupp.mem_support_iff.mpr
    rw [← f.property.2]
    exact (card_pos.mpr ⟨v,by simp⟩).ne'⟩
  exact Finite.of_injective g fun f h he => Subtype.ext (funext fun v =>
    congrArg Subtype.val (congrFun he v))

private lemma colEquiv {G : SimpleGraph V} {H : SimpleGraph W} {d : ℕ →₀ ℕ}
    (h : chromSymCoeff G d = chromSymCoeff H d) :
    Nonempty (Col G d ≃ Col H d) := by
  let := Fintype.ofFinite (Col G d)
  let := Fintype.ofFinite (Col H d)
  refine ⟨Fintype.equivOfCardEq ?_⟩
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  unfold chromSymCoeff at h
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq] at h
  exact h

private def Fit (b : I → ℕ) (f : V → ℕ) :=
  {e : I ≃ V // ∀ x, f (e x) = b x}

private def orders (G : SimpleGraph V) (b : I → ℕ) :=
  {e : I ≃ V // ∀ x y, G.Adj (e x) (e y) → b x ≠ b y}

private def pack (G : SimpleGraph V) (b : I → ℕ) :
    orders G b ≃ Σ f : Col G (hist b), Fit b f.val := by
  let toF : orders G b → Σ f : Col G (hist b), Fit b f.val := fun e =>
    ⟨⟨fun v => b (e.val.symm v), by
        intro u v huv
        exact e.property _ _ (by simpa using huv), by
        intro i
        exact card_equiv e.val.symm (fun v => by simp)⟩,
      e.val, fun x => by simp⟩
  let fromF : (Σ f : Col G (hist b), Fit b f.val) → orders G b := fun p =>
    ⟨p.2.val, fun x y hxy => by
      rw [← p.2.property x, ← p.2.property y]
      exact p.1.property.1 _ _ hxy⟩
  refine Equiv.ofBijective toF ⟨fun x y h => ?_, fun p => ⟨fromF p, ?_⟩⟩
  · exact Subtype.ext (congrArg (fun p : Σ f : Col G (hist b), Fit b f.val => p.2.val) h)
  · rcases p with ⟨⟨f,hf⟩,⟨e,he⟩⟩
    have heq : f = fun v => b (e.symm v) := funext fun v => by
      simpa using he (e.symm v)
    subst f
    rfl

private def transport {G : SimpleGraph V} {H : SimpleGraph W} {d : ℕ →₀ ℕ}
    (f : Col G d) (g : Col H d) (b : I → ℕ) : Fit b f.val ≃ Fit b g.val := by
  let k : ∀ i, {v // f.val v = i} ≃ {w // g.val w = i} :=
    fun i => Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype, Fintype.card_subtype, f.property.2, g.property.2])
  let e := Equiv.ofFiberEquiv k
  exact Equiv.subtypeEquiv (Equiv.equivCongr (Equiv.refl I) e) fun a => by
    change (∀ x, f.val (a x) = b x) ↔ ∀ x, g.val (e (a x)) = b x
    simp only [e, Equiv.ofFiberEquiv_map]

private lemma order_eq {G : SimpleGraph V} {H : SimpleGraph W}
    (h : ∀ d, chromSymCoeff G d = chromSymCoeff H d) (b : I → ℕ) :
    Nat.card (orders G b) = Nat.card (orders H b) := by
  obtain ⟨e⟩ := colEquiv (h (hist b))
  exact Nat.card_congr ((pack G b).trans
    ((Equiv.sigmaCongr e (fun f => transport f (e f) b)).trans (pack H b).symm))

private lemma forest_size (G : SimpleGraph I) (ha : G.IsAcyclic) :
    G.edgeFinset.card + Nat.card (Quotient G.reachableSetoid) = Fintype.card I := by
  have part (C : G.ConnectedComponent) :
      (∑ v : C.supp, G.degree v.val) + 2 =
        ∑ _v : C.supp, 2 := by
    have ht : (G.induce C.supp).IsTree :=
      ⟨C.maximal_connected_induce_supp.1, ha.induce _⟩
    have hd (v : C.supp) : (G.induce C.supp).degree v = G.degree v.val := by
      apply degree_induce_of_neighborSet_subset
      intro w hw
      exact (ConnectedComponent.sound (show G.Adj v.val w from hw).reachable).symm.trans v.property
    simp_rw [← hd]
    rw [sum_degrees_eq_twice_card_edges, sum_const, card_univ, smul_eq_mul]
    have := ht.card_edgeFinset
    omega
  have total (f : I → ℕ) :
      (∑ C : G.ConnectedComponent, ∑ v : C.supp, f v.val) = ∑ v, f v := by
    refine Eq.trans ?_ (Fintype.sum_fiberwise G.connectedComponentMk f)
    refine sum_congr rfl fun C _ => ?_
    congr 1
    congr 1
    exact Subsingleton.elim _ _
  have he := sum_congr (s₁ := univ) rfl (fun C _ => part C)
  rw [sum_add_distrib, total (fun x => G.degree x),
    total (fun _ => 2),
    sum_degrees_eq_twice_card_edges] at he
  simp only [sum_const, card_univ, smul_eq_mul] at he
  change G.edgeFinset.card + Nat.card G.ConnectedComponent = _
  rw [Nat.card_eq_fintype_card]
  omega

private local instance partType : Fintype (Setoid I) :=
  Fintype.ofInjective (fun R : Setoid I => R.r)
    (fun _ _ h => Setoid.ext fun x y => iff_of_eq (congrFun (congrFun h x) y))

private def blocks (S : Finset (Sym2 I)) : Setoid I :=
  (fromEdgeSet (S : Set (Sym2 I))).reachableSetoid

private def internal (G : SimpleGraph I) (R : Setoid I) : SimpleGraph I where
  Adj x y := G.Adj x y ∧ R.r x y
  symm := ⟨fun _ _ h => ⟨h.1.symm,R.symm h.2⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

private lemma subset_internal (G : SimpleGraph I) (R : Setoid I)
    (S : Finset (Sym2 I)) :
    S ⊆ (internal G R).edgeFinset ↔ S ⊆ G.edgeFinset ∧ blocks S ≤ R := by
  constructor
  · intro hs
    have hh : fromEdgeSet (S : Set (Sym2 I)) ≤ internal G R := by
      apply (fromEdgeSet_le _).mpr
      exact fun _ he => mem_edgeFinset.mp (hs he.1)
    refine ⟨hs.trans (edgeFinset_subset_edgeFinset.mpr (fun _ _ h => h.1)), ?_⟩
    intro x y h
    have hr := (reachable_iff_reflTransGen x y).mp
      (show (fromEdgeSet (S : Set (Sym2 I))).Reachable x y from h)
    clear h
    induction hr with
    | refl => exact R.refl _
    | tail _ ha ih => exact R.trans ih (hh ha).2
  · rintro ⟨hs,hR⟩ e he
    induction e using Sym2.inductionOn with
    | _ x y =>
      have ha : G.Adj x y := mem_edgeFinset.mp (hs he)
      have hb : (fromEdgeSet (S : Set (Sym2 I))).Adj x y :=
        (fromEdgeSet_adj _).mpr ⟨he,ha.ne⟩
      exact mem_edgeFinset.mpr (show (internal G R).Adj x y from ⟨ha,hR hb.reachable⟩)

private def weight (R : Setoid I) : ℤ :=
  (-1 : ℤ) ^ (Fintype.card I - Nat.card (Quotient R))

private lemma sign_eq {G : SimpleGraph I} (ha : G.IsAcyclic)
    {S : Finset (Sym2 I)} (hs : S ⊆ G.edgeFinset) :
    (-1 : ℤ) ^ S.card = weight (blocks S) := by
  let F := fromEdgeSet (S : Set (Sym2 I))
  have le : F ≤ G := (fromEdgeSet_le G).mpr fun _ he => mem_edgeFinset.mp (hs he.1)
  have eq : F.edgeFinset = S := by
    apply Finset.coe_injective
    rw [coe_edgeFinset, edgeSet_fromEdgeSet]
    exact Set.Subset.antisymm (fun _ h => h.1) (fun _ he =>
      ⟨he,G.edgeSet_subset_compl_diagSet (mem_edgeFinset.mp (hs he))⟩)
  have hc := forest_size F (IsAcyclic.comap (Hom.ofLE le) (fun _ _ h => h) ha)
  have hc' : S.card + Nat.card (Quotient F.reachableSetoid) = Fintype.card I := by
    rw [← eq]
    convert hc using 3
    all_goals ext a; simp only [mem_edgeFinset]
  change (-1 : ℤ) ^ S.card = (-1 : ℤ) ^ (Fintype.card I - Nat.card (Quotient F.reachableSetoid))
  congr 1
  exact Nat.eq_sub_of_add_eq hc'

private def cuts (G : SimpleGraph I) (R : Setoid I) : ℕ :=
  (G.edgeFinset.powerset.filter fun S => blocks S = R).card

private lemma cumul (G : SimpleGraph I) (ha : G.IsAcyclic) (R : Setoid I) :
    (∑ P : Setoid I with P ≤ R, weight P * (cuts G P : ℤ)) =
      if (internal G R).edgeFinset = ∅ then 1 else 0 := by
  let U := (internal G R).edgeFinset.powerset
  have hf (P : Setoid I) (hP : P ≤ R) :
      (U.filter fun S => blocks S = P) =
        (G.edgeFinset.powerset.filter fun S => blocks S = P) := by
    ext S
    simp only [U, mem_filter, mem_powerset, subset_internal]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,h.2.symm ▸ hP⟩,h.2⟩⟩
  have hm : ∀ S ∈ U, blocks S ∈ (univ.filter fun P : Setoid I => P ≤ R) :=
    fun S hs => mem_filter.mpr ⟨mem_univ _,((subset_internal G R S).mp (mem_powerset.mp hs)).2⟩
  rw [← sum_powerset_neg_one_pow_card]
  refine Eq.trans ?_ (sum_fiberwise_of_maps_to (g := blocks) (s := U) hm
    (fun S => (-1 : ℤ) ^ S.card))
  refine sum_congr rfl fun P hp => ?_
  rw [hf P (mem_filter.mp hp).2]
  unfold cuts
  rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun S hs => by
    obtain ⟨hS,hb⟩ := mem_filter.mp hs
    rw [sign_eq ha (mem_powerset.mp hS), hb]

/-- Count labelled spanning forests whose components are exactly the prescribed blocks. -/
private def inventory (G : SimpleGraph V) (R : Setoid I) : ℕ :=
  ∑ e : I ≃ V, cuts (G.comap e) R

omit [Fintype V] in
private lemma proper (G : SimpleGraph V) (e : I ≃ V) (b : I → ℕ) :
    (internal (G.comap e) (Setoid.ker b)).edgeFinset = ∅ ↔
      ∀ x y, G.Adj (e x) (e y) → b x ≠ b y := by
  rw [eq_empty_iff_forall_notMem]
  constructor
  · exact fun h x y ha hb => h s(x,y) (mem_edgeFinset.mpr
      (show (internal (G.comap e) (Setoid.ker b)).Adj x y from ⟨ha,hb⟩))
  · intro h a
    induction a using Sym2.inductionOn with
    | _ x y =>
      intro ha
      have hh := (mem_edgeSet _).mp (mem_edgeFinset.mp ha)
      exact h x y hh.1 hh.2

private lemma cum_orders (G : SimpleGraph V) (ha : G.IsAcyclic) (b : I → ℕ) :
    (∑ P : Setoid I with P ≤ Setoid.ker b, weight P * (inventory G P : ℤ)) =
      (Nat.card (orders G b) : ℤ) := by
  unfold inventory
  simp only [Nat.cast_sum, mul_sum]
  rw [sum_comm]
  unfold orders
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [cumul _ ((Iso.comap e G).isAcyclic_iff.mpr ha)]
  simp only [proper, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero]

private lemma kernel (R : Setoid I) : ∃ b : I → ℕ, Setoid.ker b = R := by
  let e := Fintype.equivFin I
  refine ⟨fun x => (e (Quotient.mk R x).out).val, Setoid.ext ?_⟩
  intro x y
  rw [Setoid.ker_def]
  exact ⟨fun h => Quotient.exact (Quotient.out_injective (e.injective (Fin.ext h))),
    fun h => congrArg (fun q : Quotient R => (e q.out).val) (Quotient.sound h)⟩

private lemma invert (f g : Setoid I → ℤ)
    (h : ∀ R, (∑ P : Setoid I with P ≤ R, f P) = ∑ P : Setoid I with P ≤ R, g P)
    (R : Setoid I) : f R = g R := by
  have wf : WellFounded ((· < ·) : Setoid I → Setoid I → Prop) := wellFounded_lt
  induction R using wf.induction with
  | h R ih =>
    have hm : R ∈ (univ.filter fun P : Setoid I => P ≤ R) := by simp
    have he := h R
    rw [← add_sum_erase _ _ hm, ← add_sum_erase _ g hm] at he
    have he' : (∑ P ∈ (univ.filter fun P : Setoid I => P ≤ R).erase R, f P) =
        ∑ P ∈ (univ.filter fun P : Setoid I => P ≤ R).erase R, g P := by
      exact sum_congr rfl fun P hp => ih P (lt_of_le_of_ne
        (mem_filter.mp (mem_erase.mp hp).2).2 (mem_erase.mp hp).1)
    exact add_right_cancel (he' ▸ he : f R + _ = g R + _)

theorem inventory_eq {G : SimpleGraph V} {H : SimpleGraph W}
    (ha : G.IsAcyclic) (hb : H.IsAcyclic)
    (h : ∀ d, chromSymCoeff G d = chromSymCoeff H d) (R : Setoid I) :
    inventory G R = inventory H R := by
  have eq := invert (fun P : Setoid I => weight P * (inventory G P : ℤ))
    (fun P => weight P * (inventory H P : ℤ)) (by
      intro Q
      obtain ⟨b,rfl⟩ := kernel Q
      rw [cum_orders G ha, cum_orders H hb, order_eq h]) R
  have hw : weight R ≠ 0 := by unfold weight; exact pow_ne_zero _ (by decide)
  exact_mod_cast mul_left_cancel₀ hw eq

/-- Two equally large connected pieces occur among the spanning forests. -/
private def balanced (G : SimpleGraph V) : Prop :=
  ∃ b : Fin (Fintype.card V) → Bool,
    (univ.filter fun x => b x = true).card = (univ.filter fun x => b x = false).card ∧
    0 < inventory G (Setoid.ker b)

/-- Reconstruction in the presence of a balanced cut. -/
def H1 : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W),
    Fintype.card V = Fintype.card W → 30 ≤ Fintype.card V →
    G.IsTree → H.IsTree → balanced G → balanced H →
    (∀ R : Setoid (Fin (Fintype.card V)), inventory G R = inventory H R) →
    Nonempty (G ≃g H)

/-- Reconstruction when every cut into two connected pieces is unbalanced. -/
def H2 : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W),
    Fintype.card V = Fintype.card W → 30 ≤ Fintype.card V →
    G.IsTree → H.IsTree → ¬ balanced G → ¬ balanced H →
    (∀ R : Setoid (Fin (Fintype.card V)), inventory G R = inventory H R) →
    Nonempty (G ≃g H)

theorem main : H1 → H2 → OMA.R_opg_does_the_symmetric_chromatic_function_distinguish_trees_R1.H2 := by
  intro h1 h2 V W _ _ G H hn h30 hg hh hc
  have hi := fun R : Setoid (Fin (Fintype.card V)) =>
    inventory_eq hg.isAcyclic hh.isAcyclic hc R
  have same : balanced G ↔ balanced H := by
    unfold balanced
    rw [← hn]
    simp only [hi]
  by_cases h : balanced G
  · exact h1 V W G H hn h30 hg hh h (same.mp h) hi
  · exact h2 V W G H hn h30 hg hh h (mt same.mpr h) hi

end

end OMA.R_opg_does_the_symmetric_chromatic_function_distinguish_trees_R1_H2_R2
