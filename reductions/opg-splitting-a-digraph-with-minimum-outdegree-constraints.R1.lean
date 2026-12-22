import OMAStatements.S_opg_splitting_a_digraph_with_minimum_outdegree_constraints

-- Credit: @perturbedmuffin
/-!
Square amplification uses the intermediate-vertex construction of Christoph,
Petrova and Steiner, A note on digraph splitting (arXiv:2310.08449).
Two disjoint nonempty cores suffice because a maximal extension of the first
core leaves a viable complement. A direct counting bound rules out small
counterexamples. Bounded neighborhood incidence is separated as a uniform
hypergraph two-coloring problem amenable to the symmetric Lovász local lemma.
-/
namespace OMA.R_opg_splitting_a_digraph_with_minimum_outdegree_constraints_R1

open Finset

lemma sparse_choices {V : Type*} [Fintype V] [DecidableEq V] (T : Finset V) (d : ℕ) :
    (univ.filter (fun A : Finset V => (A ∩ T).card < d)).card ≤
      (∑ i ∈ range d, T.card.choose i) * 2 ^ (Fintype.card V - T.card) := by
  classical
  let S := (range d).biUnion (fun i => T.powersetCard i)
  have count : S.card ≤ ∑ i ∈ range d, T.card.choose i := by
    simpa only [S, card_powersetCard] using
      (card_biUnion_le (s := range d) (t := fun i => T.powersetCard i))
  calc
    _ ≤ (S ×ˢ Tᶜ.powerset).card := by
      apply card_le_card_of_injOn (fun A => (A ∩ T, A ∩ Tᶜ))
      · intro A h
        have hsmall := (mem_filter.mp h).2
        exact mem_product.mpr ⟨mem_biUnion.mpr ⟨_, mem_range.mpr hsmall,
          mem_powersetCard.mpr ⟨inter_subset_right, rfl⟩⟩, mem_powerset.mpr inter_subset_right⟩
      · intro A _ B _ heq
        have h1 : A ∩ T = B ∩ T := congrArg Prod.fst heq
        have h2 : A ∩ Tᶜ = B ∩ Tᶜ := congrArg Prod.snd heq
        ext v
        by_cases h : v ∈ T
        · simpa [h] using (Finset.ext_iff.mp h1 v)
        · simpa [h] using (Finset.ext_iff.mp h2 v)
    _ ≤ _ := by
      rw [card_product, card_powerset, card_compl]
      exact Nat.mul_le_mul_right _ count

lemma splitting_by_count {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : Digraph V) [DecidableRel D.Adj] {d f : ℕ} (hd : 0 < d)
    (hf : ∀ v, f ≤ (univ.filter (fun w => D.Adj v w)).card)
    (hb : 2 * Fintype.card V * (∑ i ∈ range d, f.choose i) < 2^f)
    :
    ∃ A : Finset V, A.Nonempty ∧ Aᶜ.Nonempty ∧
      (∀ v, d ≤ (A.filter (fun w => D.Adj v w)).card) ∧
      (∀ v, d ≤ (Aᶜ.filter (fun w => D.Adj v w)).card) := by
  classical
  choose T hsub hsize using fun v => exists_subset_card_eq (hf v)
  let bad (v : V) := univ.filter (fun A : Finset V => (A ∩ T v).card < d)
  let both (v : V) := bad v ∪ (bad v).image (fun A => Aᶜ)
  let c := ∑ i ∈ range d, f.choose i
  let r := 2 ^ (Fintype.card V - f)
  have badBound (v : V) : (bad v).card ≤ c*r := by
    simpa only [bad, hsize, c, r] using sparse_choices (T v) d
  have localBound (v : V) : (both v).card ≤ 2*(c*r) := by
    have h := card_union_le (bad v) ((bad v).image (fun A => Aᶜ))
    have hi : ((bad v).image (fun A => Aᶜ)).card ≤ (bad v).card := card_image_le
    have := badBound v
    dsimp [both]
    omega
  have total : (univ.biUnion both).card < (univ : Finset (Finset V)).card := by
    apply (card_biUnion_le_card_mul univ both _ (fun v _ => localBound v)).trans_lt
    rw [card_univ, card_univ, Fintype.card_finset]
    have hfn : f ≤ Fintype.card V := (hsize (Classical.arbitrary V)) ▸ card_le_univ _
    have upper := Nat.mul_lt_mul_of_pos_right hb (by positivity : 0 < r)
    have he : 2^f * r = 2 ^ Fintype.card V := by
      rw [show r = 2^(Fintype.card V - f) from rfl, ← pow_add]
      congr 1
      omega
    calc
      _ = (2 * Fintype.card V * c) * r := by ring
      _ < 2^f * r := upper
      _ = _ := he
  obtain ⟨A, _, hA⟩ := exists_mem_notMem_of_card_lt_card total
  have good (v : V) : A ∉ both v := fun h => hA (mem_biUnion.mpr ⟨v, mem_univ _, h⟩)
  have transfer (s : Finset V) (v : V) (h : s ∉ bad v) :
      d ≤ (s.filter (fun w => D.Adj v w)).card := by
    have hsmall : d ≤ (s ∩ T v).card := le_of_not_gt fun hk => h (mem_filter.mpr ⟨mem_univ _, hk⟩)
    exact hsmall.trans (card_le_card (fun w hw => mem_filter.mpr
      ⟨(mem_inter.mp hw).1, (mem_filter.mp (hsub v (mem_inter.mp hw).2)).2⟩))
  have g₁ (v : V) := transfer A v (fun h => good v (mem_union_left _ h))
  have g₂ (v : V) := transfer Aᶜ v (fun h => good v (mem_union_right _ (mem_image.mpr ⟨Aᶜ, h, compl_compl A⟩)))
  refine ⟨A, ?_, ?_, g₁, g₂⟩
  · exact nonempty_of_ne_empty (fun he => by simpa [he, hd.ne'] using g₁ (Classical.arbitrary V))
  · exact nonempty_of_ne_empty (fun he => by simpa [he, hd.ne'] using g₂ (Classical.arbitrary V))

lemma partition_of_disjoint_cores {V : Type} [Fintype V] [DecidableEq V]
    (d : ℕ) (D : Digraph V) [DecidableRel D.Adj]
    (hmin : ∀ v, 2 * d ≤ (Finset.univ.filter (fun w => D.Adj v w)).card)
    (P Q : Finset V) (hp : P.Nonempty) (hq : Q.Nonempty) (hpq : Disjoint P Q)
    (coreP : ∀ v ∈ P, d ≤ (P.filter (fun w => D.Adj v w)).card)
    (coreQ : ∀ v ∈ Q, d ≤ (Q.filter (fun w => D.Adj v w)).card) :
    ∃ A : Finset V, A.Nonempty ∧ Aᶜ.Nonempty ∧
      (∀ v ∈ A, d ≤ (A.filter (fun w => D.Adj v w)).card) ∧
      (∀ v ∈ Aᶜ, d ≤ (Aᶜ.filter (fun w => D.Adj v w)).card) := by
  classical
  let family := Finset.univ.filter (fun A : Finset V =>
    P ⊆ A ∧ Disjoint A Q ∧ ∀ v ∈ A, d ≤ (A.filter (D.Adj v)).card)
  have hstart : P ∈ family := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hpq, coreP⟩
  obtain ⟨A, hA, hmax⟩ := family.exists_max_image Finset.card ⟨P, hstart⟩
  obtain ⟨hPA, hAQ, hcore⟩ := (Finset.mem_filter.mp hA).2
  have hQB : Q ⊆ Aᶜ := fun v hv => Finset.mem_compl.mpr fun hin =>
    Finset.disjoint_left.mp hAQ hin hv
  have mono (v : V) {X Y : Finset V} (hXY : X ⊆ Y) :
      (X.filter (D.Adj v)).card ≤ (Y.filter (D.Adj v)).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ hXY)
  refine ⟨A, hp.mono hPA, hq.mono hQB, hcore, ?_⟩
  intro v hv
  by_cases hvQ : v ∈ Q
  · exact (coreQ v hvQ).trans (mono v hQB)
  have hvA := Finset.mem_compl.mp hv
  have hfew : (A.filter (D.Adj v)).card < d := by
    by_contra! henough
    have hinc : A ⊆ insert v A := Finset.subset_insert _ _
    have hnew : insert v A ∈ family := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPA.trans hinc, ?_, ?_⟩
      · refine Finset.disjoint_left.mpr ?_
        intro x hx hxQ
        rcases Finset.mem_insert.mp hx with rfl | hA'
        · exact hvQ hxQ
        · exact Finset.disjoint_left.mp hAQ hA' hxQ
      · intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hin
        · exact henough.trans (mono _ hinc)
        · exact (hcore _ hin).trans (mono _ hinc)
    have hcard := hmax (insert v A) hnew
    rw [Finset.card_insert_of_notMem hvA] at hcard
    omega
  have hdisj : Disjoint (A.filter (D.Adj v)) (Aᶜ.filter (D.Adj v)) := by
    refine Finset.disjoint_left.mpr fun w hw hw' => ?_
    exact Finset.mem_compl.mp (Finset.mem_filter.mp hw').1 (Finset.mem_filter.mp hw).1
  have hsum : (A.filter (D.Adj v)).card + (Aᶜ.filter (D.Adj v)).card =
      (Finset.univ.filter (D.Adj v)).card := by
    rw [← Finset.card_union_of_disjoint hdisj, ← Finset.filter_union, Finset.union_compl]
  have combine {i j t : ℕ} (hi : i < d) (ht : 2 * d ≤ t) (hs : i + j = t) : d ≤ j := by
    omega
  exact combine hfew (hmin v) hsum

/-- Choose disjoint blocks of `r` outneighbors at each original vertex. -/
lemma block_embeddings {V : Type} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (r : ℕ) (hdegree : ∀ v, r * r ≤ (Finset.univ.filter (fun w => D.Adj v w)).card) :
    ∃ e : V → ((Fin r × Fin r) ↪ V), ∀ v i j, D.Adj v (e v (i, j)) := by
  classical
  have each (v : V) : ∃ e : (Fin r × Fin r) ↪ V, ∀ i j, D.Adj v (e (i, j)) := by
    let s := Finset.univ.filter fun w => D.Adj v w
    have hcard : Fintype.card (Fin r × Fin r) ≤ s.card := by simpa [s] using hdegree v
    obtain ⟨g, hg⟩ := Function.Embedding.exists_of_card_le_finset hcard
    exact ⟨g, fun i j => (Finset.mem_filter.mp (hg ⟨(i, j), rfl⟩)).2⟩
  choose e he using each
  exact ⟨e, he⟩

/-- A loopless, regular, bipartite incidence digraph on the two summands. -/
lemma exists_block_gadget {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}
    (e : V → ((Fin r × Fin r) ↪ V)) :
    ∃ G : Digraph (V ⊕ (V × Fin r)), ∃ dec : DecidableRel G.Adj,
      (∀ u w, G.Adj u w ↔ match u, w with
        | .inl v, .inr (v', _) => v = v'
        | .inr (v, i), .inl w => ∃ j, e v (i, j) = w
        | _, _ => False) ∧
      (∀ v, ¬ G.Adj v v) ∧
      ∀ v, (@Finset.filter _ (G.Adj v) (dec v) Finset.univ).card = r := by
  classical
  let G : Digraph (V ⊕ (V × Fin r)) := ⟨fun u w => match u, w with
    | .inl v, .inr (v', _) => v = v'
    | .inr (v, i), .inl w => ∃ j, e v (i, j) = w
    | _, _ => False⟩
  refine ⟨G, Classical.decRel _, fun _ _ => Iff.rfl, ?_, ?_⟩
  · intro v
    cases v <;> exact id
  intro v
  change (Finset.univ.filter (G.Adj v)).card = r
  have hcount {W : Type} [Fintype W] {s : Finset W} (f : Fin r → W)
      (hf : Function.Injective f) (hmem : ∀ a, f a ∈ s)
      (hsurj : ∀ w ∈ s, ∃ a, f a = w) : s.card = r := by
    have hcard := Finset.card_bij (s := (Finset.univ : Finset (Fin r))) (t := s)
      (fun a _ => f a) (fun a _ => hmem a) (fun _ _ _ _ h => hf h)
      (fun w hw => by obtain ⟨a, ha⟩ := hsurj w hw; exact ⟨a, Finset.mem_univ _, ha⟩)
    simpa only [Finset.card_univ, Fintype.card_fin] using hcard.symm
  cases v with
  | inl v =>
    apply hcount (fun i => Sum.inr (v, i)) (fun _ _ h => congrArg Prod.snd (Sum.inr.inj h))
    · exact fun _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    · intro w hw
      have ha := (Finset.mem_filter.mp hw).2
      cases w with
      | inl _ => exact False.elim ha
      | inr vi => obtain ⟨v', i⟩ := vi; exact ⟨i, by rw [show v = v' from ha]⟩
  | inr vi =>
    obtain ⟨v, i⟩ := vi
    apply hcount (fun j => Sum.inl (e v (i, j)))
      (fun _ _ h => congrArg Prod.snd ((e v).injective (Sum.inl.inj h)))
    · exact fun j => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, rfl⟩⟩
    · intro w hw
      have ha := (Finset.mem_filter.mp hw).2
      cases w with
      | inl w => obtain ⟨j, hj⟩ := ha; exact ⟨j, congrArg Sum.inl hj⟩
      | inr _ => exact False.elim ha

lemma project_gadget_core {V : Type*} [Fintype V] [DecidableEq V] {r k : ℕ}
    (D : Digraph V) [DecidableRel D.Adj] (e : V → ((Fin r × Fin r) ↪ V))
    (he : ∀ v i j, D.Adj v (e v (i,j)))
    (G : Digraph (V ⊕ (V × Fin r))) [DecidableRel G.Adj]
    (edges : ∀ x y, G.Adj x y ↔ match x, y with
      | .inl v, .inr (u, _) => v = u
      | .inr (v, i), .inl w => ∃ j, e v (i,j) = w
      | _, _ => False)
    (W : Finset (V ⊕ (V × Fin r))) (hw : W.Nonempty) (hk : 0 < k)
    (hc : ∀ x ∈ W, k ≤ (W.filter (G.Adj x)).card) :
    let P := univ.filter (fun v : V => Sum.inl v ∈ W)
    P.Nonempty ∧ ∀ v ∈ P, k*k ≤ (P.filter (D.Adj v)).card := by
  classical
  let P := univ.filter (fun v : V => Sum.inl v ∈ W)
  change P.Nonempty ∧ _
  have pmem {v : V} : v ∈ P ↔ Sum.inl v ∈ W := by simp [P]
  constructor
  · obtain ⟨x,hx⟩ := hw
    cases x with
    | inl v => exact ⟨v, pmem.mpr hx⟩
    | inr s =>
      obtain ⟨w,hw⟩ := card_pos.mp (hk.trans_le (hc _ hx))
      obtain ⟨hW,hE⟩ := mem_filter.mp hw
      cases w with
      | inl v => exact ⟨v, pmem.mpr hW⟩
      | inr t => exact ((edges _ _).mp hE).elim
  · intro v hv
    let I := univ.filter (fun i : Fin r => Sum.inr (v,i) ∈ W)
    let J := fun i : Fin r => univ.filter (fun j : Fin r => Sum.inl (e v (i,j)) ∈ W)
    have hI : k ≤ I.card := by
      apply (hc _ (pmem.mp hv)).trans
      have hsub : W.filter (G.Adj (.inl v)) ⊆ I.image (fun i => Sum.inr (v,i)) := by
        intro w hw
        obtain ⟨hm,ha⟩ := mem_filter.mp hw
        cases w with
        | inl w => exact ((edges _ _).mp ha).elim
        | inr s =>
          obtain ⟨u,i⟩ := s
          obtain rfl : v=u := (edges _ _).mp ha
          exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _,hm⟩,rfl⟩
      exact (card_le_card hsub).trans card_image_le
    have hJ (i : Fin r) (hi : i ∈ I) : k ≤ (J i).card := by
      apply (hc _ (mem_filter.mp hi).2).trans
      have hsub : W.filter (G.Adj (.inr (v,i))) ⊆
          (J i).image (fun j => Sum.inl (e v (i,j))) := by
        intro w hw
        obtain ⟨hm,ha⟩ := mem_filter.mp hw
        cases w with
        | inr s => exact ((edges _ _).mp ha).elim
        | inl w =>
          obtain ⟨j,rfl⟩ := (edges _ _).mp ha
          exact mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _,hm⟩, rfl⟩
      exact (card_le_card hsub).trans card_image_le
    calc
      k*k ≤ I.card*k := Nat.mul_le_mul_right k hI
      _ = ∑ i ∈ I, k := by simp
      _ ≤ ∑ i ∈ I, (J i).card := Finset.sum_le_sum hJ
      _ = (I.sigma J).card := (card_sigma I J).symm
      _ ≤ (P.filter (D.Adj v)).card := by
        apply card_le_card_of_injOn (fun s : (i : Fin r) × Fin r => e v (s.1,s.2))
        · intro s hs
          obtain ⟨_,hj⟩ := mem_sigma.mp hs
          exact mem_filter.mpr ⟨pmem.mpr (mem_filter.mp hj).2, he _ _ _⟩
        · rintro ⟨i,j⟩ _ ⟨i',j'⟩ _ h
          have eq := (e v).injective h
          exact congrArg (fun z : Fin r × Fin r => Sigma.mk (β := fun _ : Fin r => Fin r) z.1 z.2) eq

lemma block_amplification (r k d : ℕ) (hk : 0 < k) (hd : d ≤ k * k)
    (packing : ∀ (U : Type) [Fintype U] [DecidableEq U] [Nonempty U]
      (G : Digraph U) [DecidableRel G.Adj],
      (∀ v, ¬ G.Adj v v) →
      (∀ v, (Finset.univ.filter (G.Adj v)).card = r) →
      (∃ L : Finset U, ∀ x y, G.Adj x y → (x ∈ L ↔ y ∉ L)) →
      ∃ P Q : Finset U, P.Nonempty ∧ Q.Nonempty ∧ Disjoint P Q ∧
        (∀ v ∈ P, k ≤ (P.filter (G.Adj v)).card) ∧
        (∀ v ∈ Q, k ≤ (Q.filter (G.Adj v)).card)) :
    ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
      (D : Digraph V) [DecidableRel D.Adj],
      (∀ v, ¬ D.Adj v v) →
      (∀ v, max (r * r) (2 * d) ≤ (Finset.univ.filter (fun w => D.Adj v w)).card) →
      ∃ A : Finset V, A.Nonempty ∧ Aᶜ.Nonempty ∧
        (∀ v ∈ A, d ≤ (A.filter (fun w => D.Adj v w)).card) ∧
        (∀ v ∈ Aᶜ, d ≤ (Aᶜ.filter (fun w => D.Adj v w)).card) := by
  classical
  intro V _ _ _ D _ _ hmin
  obtain ⟨e, he⟩ := block_embeddings D r (fun v => (le_max_left _ _).trans (hmin v))
  obtain ⟨G, dec, edges, loop, degree⟩ := exists_block_gadget e
  let L := Finset.univ.filter (fun x : V ⊕ (V × Fin r) => ∃ v, x = Sum.inl v)
  have bipartite : ∀ x y, G.Adj x y → (x ∈ L ↔ y ∉ L) := by
    rintro (v | vi) (w | wj) hxy
    · exact ((edges _ _).mp hxy).elim
    · simp [L]
    · simp [L]
    · exact ((edges _ _).mp hxy).elim
  obtain ⟨W, Z, hW, hZ, hWZ, coreW, coreZ⟩ := packing _ G loop degree ⟨L, bipartite⟩
  let P := Finset.univ.filter (fun v : V => Sum.inl v ∈ W)
  let Q := Finset.univ.filter (fun v : V => Sum.inl v ∈ Z)
  obtain ⟨hp, cp⟩ := project_gadget_core D e he G edges W hW hk coreW
  obtain ⟨hq, cq⟩ := project_gadget_core D e he G edges Z hZ hk coreZ
  have hpq : Disjoint P Q := Finset.disjoint_left.mpr fun _ hv hw =>
    Finset.disjoint_left.mp hWZ (Finset.mem_filter.mp hv).2 (Finset.mem_filter.mp hw).2
  exact partition_of_disjoint_cores d D (fun v => (le_max_right _ _).trans (hmin v))
    P Q hp hq hpq (fun v hv => hd.trans (cp v hv)) (fun v hv => hd.trans (cq v hv))


/-- Pack two disjoint 2-cores in the large, high-indegree regular bipartite case. -/
def H1 : Prop := ∃ r : ℕ, 32 ≤ r ∧
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (D : Digraph V) [DecidableRel D.Adj],
    (∀ v, ¬ D.Adj v v) → (∀ v, (univ.filter (D.Adj v)).card = r) →
    (∃ L : Finset V, ∀ x y, D.Adj x y → (x ∈ L ↔ y ∉ L)) →
    2^r ≤ 2 * Fintype.card V * (1+r) →
    (∃ z, 2^r < 6*(r+1)*(r*(univ.filter (fun v => D.Adj v z)).card+1)) →
    ∃ P Q : Finset V, P.Nonempty ∧ Q.Nonempty ∧ Disjoint P Q ∧
      (∀ v ∈ P, 2 ≤ (P.filter (D.Adj v)).card) ∧
      (∀ v ∈ Q, 2 ≤ (Q.filter (D.Adj v)).card)

/-- A uniform hypergraph admits two colors occurring twice each on every edge
under the symmetric local-lemma bound on vertex incidence. -/
def H2 : Prop := ∀ (V I : Type) [Fintype V] [Fintype I] [DecidableEq V]
    (r : ℕ) (S : I → Finset V), 32 ≤ r → (∀ i, (S i).card = r) →
    (∀ z, 6 * (r+1) * (r*(univ.filter (fun i => z ∈ S i)).card+1) ≤ 2^r) →
    ∃ A : Finset V, ∀ i, 2 ≤ (A ∩ S i).card ∧ 2 ≤ (Aᶜ ∩ S i).card

theorem main : H1 → H2 → type_of% @OMA.S_opg_splitting_a_digraph_with_minimum_outdegree_constraints.main := by
  classical
  rintro ⟨r,hr,pack⟩ color
  let Split (k f : ℕ) : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (D : Digraph V) [DecidableRel D.Adj], (∀ v, ¬D.Adj v v) →
    (∀ v, f ≤ (univ.filter (D.Adj v)).card) →
    ∃ A : Finset V, A.Nonempty ∧ Aᶜ.Nonempty ∧
      (∀ v ∈ A, k ≤ (A.filter (D.Adj v)).card) ∧
      (∀ v ∈ Aᶜ, k ≤ (Aᶜ.filter (D.Adj v)).card)
  have base : Split 2 (max (r*r) (2*2)) := by
    apply block_amplification r 2 2 (by decide) (by decide)
    intro U _ _ _ G _ loop reg bip
    by_cases small : 2 * Fintype.card U * (1+r) < 2^r
    · have hsum : ∑ i ∈ range 2, r.choose i = 1+r := by simp [sum_range_succ]
      obtain ⟨A,ha,hb,ca,cb⟩ := splitting_by_count G (d := 2) (f := r) (by decide)
        (fun v => (reg v).ge) (by rwa [hsum])
      exact ⟨A,Aᶜ,ha,hb,disjoint_compl_right,fun v _ => ca v,fun v _ => cb v⟩
    by_cases high : ∃ z, 2^r < 6*(r+1)*(r*(univ.filter (fun v => G.Adj v z)).card+1)
    · exact pack U G loop reg bip (by omega) high
    let S (v : U) := univ.filter (G.Adj v)
    obtain ⟨A,hA⟩ := color U U r S hr reg (fun z => by
      simpa only [S, mem_filter, mem_univ, true_and] using
        (le_of_not_gt (fun hz => high ⟨z,hz⟩)))
    have ident (T : Finset U) (v : U) : T ∩ S v = T.filter (G.Adj v) := by
      ext w
      simp [S]
    simp only [ident] at hA
    have nonemp (T : Finset U) (h : ∀ v, 2 ≤ (T.filter (G.Adj v)).card) : T.Nonempty := by
      obtain ⟨v⟩ := ‹Nonempty U›
      apply nonempty_of_ne_empty
      rintro rfl
      simpa using h v
    exact ⟨A,Aᶜ,nonemp A (fun v => (hA v).1),nonemp Aᶜ (fun v => (hA v).2),
      disjoint_compl_right,fun v _ => (hA v).1,fun v _ => (hA v).2⟩
  have grow (i : ℕ) : ∃ f : ℕ, Split (i+2) f := by
    induction i with
    | zero => exact ⟨_,base⟩
    | succ i ih =>
      obtain ⟨f,hf⟩ := ih
      refine ⟨_,block_amplification f (i+2) ((i+1)+2) (by omega) (by nlinarith) ?_⟩
      intro U _ _ _ G _ loop reg _
      obtain ⟨A,ha,hb,ca,cb⟩ := hf U G loop (fun v => (reg v).ge)
      exact ⟨A,Aᶜ,ha,hb,disjoint_compl_right,ca,cb⟩
  intro d
  obtain ⟨f,hf⟩ := grow d
  refine ⟨f,?_⟩
  intro V _ _ _ D _ hl hmin
  obtain ⟨A,ha,hb,ca,cb⟩ := hf V D hl hmin
  exact ⟨A,ha,hb,fun v hv => (by omega : d ≤ d+2).trans (ca v hv),
    fun v hv => (by omega : d ≤ d+2).trans (cb v hv)⟩

end OMA.R_opg_splitting_a_digraph_with_minimum_outdegree_constraints_R1
