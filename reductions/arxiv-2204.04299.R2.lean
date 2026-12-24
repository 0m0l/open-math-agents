import OMAStatements.S_arxiv_2204_04299

-- Reduction arxiv-2204.04299.R2 of Maximally Edge-Connected Realizations and Kundu's $k$-factor Theorem
-- Credit: @Cameron-Lyons

/-!
# From prescribed degrees to one-factorization of ordered regular graphs

Suppose a counterexample exists at a given n and k. Kundu supplies disjoint
red and white graphs with red degrees d minus k and constant white degree k.
Choose a counterexample maximizing the sum of squared red degrees. Sort by
nonincreasing red degree, and among realizations of that labeled sequence
minimize the sum over white edges of the product of the two ranks.

Now consider distinct vertices i < j and x < y with ix and jy white but
iy and jx nonwhite. Switch ix,jy to iy,jx. If the nonwhite colors agree
this decreases the second objective. If they differ, one can move a red
degree uphill. This increases the first objective and preserves failure
because any solution to the new instance transfers back by an alternating
chain. This last ingredient builds on LTS note 2469005 by bravehon8690.

Thus the white graph is maximal for the Bruhat graph order in the sense
of Fernandes and Furtado, Extremal matrices for the Bruhat-graph order,
Remark 2.5, doi 10.1080/03081087.2020.1749540. No classification theorem
is used here. See obstruction for the precise implication.

The two remaining questions only concern those regular graphs. They no
longer involve an ambient prescribed degree sequence. Bipartite graphs
and all degrees at most three are handled unconditionally below. In the
cubic case the order forces a triangle. Removing a perfect matching
through the appropriate edge of that triangle leaves a bipartite graph.
The low-degree conclusion for the original conjecture is known. The
argument here goes by way of a different sufficient condition.

The LTS Wiki source lines identify the prior proofs used, in particular
the Kundu argument of zxcipo753 and the necessity proof of bigdegenenergy.
-/

namespace OMA.R_arxiv_2204_04299_R2

open OMA.S_arxiv_2204_04299 Finset

/-- The set of vertices at which the two rows are switched. Every matching
has both its endpoints in the set or neither. The two red sets A and B
have exactly one and zero selected elements respectively. -/
theorem switch_chain {V I : Type*} [Fintype V] [DecidableEq V]
    (T A B : Finset V) (a b : I → V)
    (ha : A ⊆ T) (hsize : B.card < A.card)
    (ha' : ∀ i, a i ∉ A) (hb' : ∀ i, b i ∉ B)
    (hai : Function.Injective a) (hbi : Function.Injective b)
    (ht : ∀ i, b i ∈ T → a i ∈ T) :
    ∃ S ⊆ T, (S ∩ A).card = 1 ∧ Disjoint S B ∧ ∀ i, a i ∈ S ↔ b i ∈ S := by
  classical
  let P := fun (w : V) (S : Finset V) =>
    w ∈ T ∧ S ⊆ T ∧ w ∉ S ∧ ((insert w S) ∩ A).card = 1 ∧ Disjoint S B ∧
      ∀ i, a i ∈ insert w S ↔ b i ∈ S
  let R := univ.filter fun w => ∃ S, P w S
  have hr (w : V) : w ∈ R ↔ ∃ S, P w S := by simp [R]
  have hrA : A ⊆ R := by
    intro w hw
    refine (hr w).mpr ⟨∅, ha hw, empty_subset _, notMem_empty _, ?_, disjoint_empty_left _, ?_⟩
    · simp [hw]
    intro i
    have hn : a i ≠ w := fun he => ha' i (he.symm ▸ hw)
    simp [hn]
  have step (i : I) (hi : b i ∈ R) : a i ∈ R := by
    obtain ⟨S, hw, hs, hw', hc, hd, hm⟩ := (hr _).mp hi
    have hn : a i ∉ insert (b i) S := mt (hm i).mp hw'
    refine (hr _).mpr ⟨insert (b i) S, ht i hw, insert_subset hw hs, hn, ?_, ?_, ?_⟩
    · have he : insert (a i) (insert (b i) S) ∩ A = insert (b i) S ∩ A := by
        ext z
        by_cases hz : z = a i
        · subst z; simp [ha']
        simp [hz]
      rw [he, hc]
    · exact disjoint_insert_left.mpr ⟨hb' i, hd⟩
    intro j
    rw [mem_insert, hm j, mem_insert, hai.eq_iff, hbi.eq_iff]
  have terminal : ∃ w ∈ R \ B, ¬ ∃ i, b i = w := by
    by_contra h
    have hex : ∀ w ∈ R \ B, ∃ i, b i = w := by
      intro w hw
      by_contra hn
      exact h ⟨w,hw,hn⟩
    have hu := card_le_card hrA
    have hl := le_card_sdiff B R
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (R \ B).card by omega)
    have : Nonempty I := ⟨(hex w hw).choose⟩
    choose! f hf using hex
    have hle : (R \ B).card ≤ (R \ A).card := by
      apply card_le_card_of_injOn (fun w => a (f w))
      · intro w hw
        exact mem_sdiff.mpr ⟨step _ (by rw [hf w hw]; exact (mem_sdiff.mp hw).1), ha' _⟩
      intro w hw z hz he
      exact (hf _ hw).symm.trans ((congrArg b (hai he)).trans (hf _ hz))
    rw [card_sdiff_of_subset hrA] at hle
    omega
  obtain ⟨w, hw, hne⟩ := terminal
  obtain ⟨hwR, hwB⟩ := mem_sdiff.mp hw
  obtain ⟨S, ht', hs, _, hc, hd, hm⟩ := (hr _).mp hwR
  refine ⟨insert w S, insert_subset ht' hs, hc, disjoint_insert_left.mpr ⟨hwB, hd⟩, ?_⟩
  intro i
  rw [hm i, mem_insert]
  exact (or_iff_right (fun he => hne ⟨i,he⟩)).symm

section
variable {V : Type*} [Finite V] [DecidableEq V]

/-- Apply the very same permutation of pairs to every color class. In rows
u and v, exchange the entries indexed by S. At other vertices this induces
a permutation of the neighbors. -/
theorem row_switch {u v : V} (S : Finset V) (hu : u ∉ S) (hv : v ∉ S) :
    ∃ F : SimpleGraph V → SimpleGraph V,
      (∀ G : SimpleGraph V, ∀ x y, (F G).Adj x y ↔
        G.Adj (if y ∈ S then Equiv.swap u v x else x)
          (if x ∈ S then Equiv.swap u v y else y)) ∧
      (∀ G H, Disjoint G H → Disjoint (F G) (F H)) ∧
      (∀ G, ∀ z, z ≠ u → z ≠ v →
        ((F G).neighborSet z).ncard = (G.neighborSet z).ncard) ∧
      (∀ G, ((F G).neighborSet u).ncard + (G.neighborSet u ∩ (S : Set V)).ncard =
        (G.neighborSet u).ncard + (G.neighborSet v ∩ (S : Set V)).ncard) ∧
      (∀ G, ((F G).neighborSet v).ncard + (G.neighborSet v ∩ (S : Set V)).ncard =
        (G.neighborSet v).ncard + (G.neighborSet u ∩ (S : Set V)).ncard) := by
  let e := Equiv.swap u v
  let p := fun (x y : V) => if y ∈ S then e x else x
  let F : SimpleGraph V → SimpleGraph V := fun G =>
    { Adj := fun x y => G.Adj (p x y) (p y x)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => h.ne rfl⟩ }
  have hf (G : SimpleGraph V) (x y : V) : (F G).Adj x y ↔ G.Adj (p x y) (p y x) := Iff.rfl
  have hs (G : SimpleGraph V) (x : V) (hx : x ∉ S) :
      ((F G).neighborSet x).ncard + (G.neighborSet x ∩ (S : Set V)).ncard =
        (G.neighborSet x).ncard + (G.neighborSet (e x) ∩ (S : Set V)).ncard := by
    have h₁ : (F G).neighborSet x ∩ (S : Set V) = G.neighborSet (e x) ∩ (S : Set V) := by
      ext y
      by_cases hy : y ∈ S <;> simp [hf, p, hx, hy]
    have h₂ : (F G).neighborSet x \ (S : Set V) = G.neighborSet x \ (S : Set V) := by
      ext y
      by_cases hy : y ∈ S <;> simp [hf, p, hx, hy]
    have a := Set.ncard_inter_add_ncard_sdiff_eq_ncard ((F G).neighborSet x) (S : Set V)
    rw [h₁, h₂] at a
    have b := Set.ncard_inter_add_ncard_sdiff_eq_ncard (G.neighborSet x) (S : Set V)
    omega
  refine ⟨F, hf, ?_, ?_, fun G => ?_, fun G => ?_⟩
  · intro G H hd
    exact SimpleGraph.disjoint_left.mpr fun _ _ h₁ h₂ =>
      SimpleGraph.disjoint_left.mp hd _ _ h₁ h₂
  · intro G z hzu hzv
    have hz (y : V) : p z y = z := by simp [p, e, Equiv.swap_apply_of_ne_of_ne hzu hzv]
    by_cases hm : z ∈ S
    · have he : (F G).neighborSet z = e ⁻¹' (G.neighborSet z) := by
        ext y
        simp only [SimpleGraph.mem_neighborSet, hf, hz, Set.mem_preimage]
        simp [p, hm]
      rw [he, Set.ncard_preimage_of_injective_subset_range e.injective
        (by simp [e.surjective.range_eq])]
    have he : (F G).neighborSet z = G.neighborSet z := by
      ext y
      simp only [SimpleGraph.mem_neighborSet, hf, hz]
      simp [p, hm]
    rw [he]
  · simpa only [e, Equiv.swap_apply_left] using hs G u hu
  · simpa only [e, Equiv.swap_apply_right] using hs G v hv

end

section

variable {V : Type*} [DecidableEq V]

theorem pair_count (G : SimpleGraph V) {a x y : V} (hx : G.Adj a x)
    (hy : ¬ G.Adj a y) :
    (G.neighborSet a ∩ (↑({x,y} : Finset V) : Set V)).ncard = 1 := by
  have he : G.neighborSet a ∩ (↑({x,y} : Finset V) : Set V) = {x} := by
    ext z
    simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet, mem_coe,
      mem_insert, mem_singleton, Set.mem_singleton_iff]
    grind
  rw [he, Set.ncard_singleton]

theorem switch_regular {u v x y : V}
    (G : SimpleGraph V) (hu₁ : G.Adj u x) (hu₂ : ¬ G.Adj u y)
    (hv₁ : ¬ G.Adj v x) (hv₂ : G.Adj v y)
    {F : SimpleGraph V → SimpleGraph V}
    (ho : ∀ G, ∀ z, z ≠ u → z ≠ v → ((F G).neighborSet z).ncard = (G.neighborSet z).ncard)
    (hl : ∀ G, ((F G).neighborSet u).ncard + (G.neighborSet u ∩ (↑({x,y} : Finset V) : Set V)).ncard =
        (G.neighborSet u).ncard + (G.neighborSet v ∩ (↑({x,y} : Finset V) : Set V)).ncard)
    (hr : ∀ G, ((F G).neighborSet v).ncard + (G.neighborSet v ∩ (↑({x,y} : Finset V) : Set V)).ncard =
        (G.neighborSet v).ncard + (G.neighborSet u ∩ (↑({x,y} : Finset V) : Set V)).ncard) :
    ∀ z, ((F G).neighborSet z).ncard = (G.neighborSet z).ncard := by
  have h₁ := pair_count G hu₁ hu₂
  have h₂ := pair_count G hv₂ hv₁
  rw [Finset.pair_comm] at h₂
  intro z
  by_cases hzu : z = u
  · subst z
    have := hl G
    omega
  by_cases hzv : z = v
  · subst z
    have := hr G
    omega
  exact ho G z hzu hzv

end

theorem twoSwitch_isRealization {n : ℕ} {G : SimpleGraph (Fin n)} {d : Fin n → ℕ}
    (hG : IsRealization G d) {a b c e : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hae : a ≠ e) (hbc : b ≠ c) (hbe : b ≠ e) (hce : c ≠ e)
    (hGab : G.Adj a b) (hGce : G.Adj c e) (hGac : ¬ G.Adj a c) (hGbe : ¬ G.Adj b e) :
    ∃ G' : SimpleGraph (Fin n), IsRealization G' d ∧ ∀ p q, G'.Adj p q ↔
      (¬ (s(p, q) = s(a, b) ∨ s(p, q) = s(c, e))) ∧
        (s(p, q) = s(a, c) ∨ s(p, q) = s(b, e) ∨ G.Adj p q) := by
  have hb : b ∉ ({a,e} : Finset (Fin n)) := by simp [hab.symm, hbe]
  have hc : c ∉ ({a,e} : Finset (Fin n)) := by simp [hac.symm, hce]
  obtain ⟨F,hf,_,ho,hl,hr⟩ := row_switch _ hb hc
  refine ⟨F G, fun z => (switch_regular G hGab.symm hGbe
    (fun h => hGac h.symm) hGce ho hl hr z).trans (hG z), ?_⟩
  intro p q
  rw [hf]
  have hGba := hGab.symm
  have hGec := hGce.symm
  have hGca : ¬ G.Adj c a := fun h => hGac h.symm
  have hGeb : ¬ G.Adj e b := fun h => hGbe h.symm
  simp only [mem_insert, mem_singleton, Equiv.swap_apply_def, Sym2.eq_iff]
  grind

/-! ### Kundu's theorem

The following proof is adapted from the indicated LTS reduction.
The degree-preserving operation is the row switch proved above, and the
discrepancy statistic is local to the proof.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d32f6e81f219d3c62a45f508d14aded44ebbe549/reductions/arxiv-2204.04299.R1.H2.R1.lean#L33-L38 (via LTS Wiki)
private lemma card_neighborFinset_eq_of_isRealization {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {d : Fin n → ℕ} (hG : IsRealization G d) (v : Fin n) :
    (G.neighborFinset v).card = d v := by
  have h1 := hG v
  rw [← G.coe_neighborFinset, Set.ncard_coe_finset] at h1
  exact h1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d32f6e81f219d3c62a45f508d14aded44ebbe549/reductions/arxiv-2204.04299.R1.H2.R1.lean#L240-L443 (via LTS Wiki)
lemma kundu_k_factor {n k : ℕ} (hk : 0 < k) {d : Fin n → ℕ}
    (hdk : ∀ v, k ≤ d v) (hg : IsGraphic d) (hr : IsGraphic (fun v => d v - k)) :
    ∃ G H : SimpleGraph (Fin n),
      IsRealization G d ∧ IsRealization H (fun v => d v - k) ∧ H ≤ G := by
  classical
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/d32f6e81f219d3c62a45f508d14aded44ebbe549/reductions/arxiv-2204.04299.R1.H2.R1.lean#L235-L238 (via LTS Wiki)
  let bluePairs := fun (G H : SimpleGraph (Fin n)) =>
    Finset.univ.filter (fun p : Fin n × Fin n => H.Adj p.1 p.2 ∧ ¬ G.Adj p.1 p.2)
  have hex : ∃ m : ℕ, ∃ G H : SimpleGraph (Fin n),
      IsRealization G d ∧ IsRealization H (fun v => d v - k) ∧ (bluePairs G H).card = m := by
    obtain ⟨G, hG⟩ := hg
    obtain ⟨H, hH⟩ := hr
    exact ⟨(bluePairs G H).card, G, H, hG, hH, rfl⟩
  let m₀ := Nat.find hex
  obtain ⟨G, H, hG, hH, hm₀⟩ := Nat.find_spec hex
  have hmin : ∀ G' H' : SimpleGraph (Fin n),
      IsRealization G' d → IsRealization H' (fun v => d v - k) →
      m₀ ≤ (bluePairs G' H').card := fun G' H' hG' hH' =>
    Nat.find_min' hex ⟨G', H', hG', hH', rfl⟩
  let redNbhd : Fin n → Finset (Fin n) :=
    fun v => Finset.univ.filter (fun w => G.Adj v w ∧ ¬ H.Adj v w)
  let blueNbhd : Fin n → Finset (Fin n) :=
    fun v => Finset.univ.filter (fun w => H.Adj v w ∧ ¬ G.Adj v w)
  have hdeg_rel : ∀ v : Fin n, (redNbhd v).card = (blueNbhd v).card + k := by
    intro v
    let common := Finset.univ.filter (fun w => G.Adj v w ∧ H.Adj v w)
    have hGsplit : G.neighborFinset v = common ∪ redNbhd v := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, common, redNbhd,
        Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    have hGdisj : Disjoint common (redNbhd v) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      simp only [common, redNbhd, Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
      exact hw2.2 hw1.2
    have hHsplit : H.neighborFinset v = common ∪ blueNbhd v := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, common, blueNbhd,
        Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    have hHdisj : Disjoint common (blueNbhd v) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      simp only [common, blueNbhd, Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
      exact hw2.2 hw1.1
    have hGcard : d v = common.card + (redNbhd v).card := by
      rw [← card_neighborFinset_eq_of_isRealization hG v, hGsplit,
        Finset.card_union_of_disjoint hGdisj]
    have hHcard : d v - k = common.card + (blueNbhd v).card := by
      rw [← card_neighborFinset_eq_of_isRealization hH v, hHsplit,
        Finset.card_union_of_disjoint hHdisj]
    have hv := hdk v
    omega
  have hbridge : ∀ u v x y : Fin n,
      (H.Adj u v ∧ ¬ G.Adj u v) → (G.Adj u x ∧ ¬ H.Adj u x) → (G.Adj v y ∧ ¬ H.Adj v y) →
      x ≠ y → (G.Adj x y ∧ ¬ H.Adj x y) := by
    intro u v x y hBuv hRux hRvy hxy
    have huv : u ≠ v := H.ne_of_adj hBuv.1
    have hux : u ≠ x := G.ne_of_adj hRux.1
    have hvy : v ≠ y := G.ne_of_adj hRvy.1
    have hvx : v ≠ x := fun h => hRux.2 (h ▸ hBuv.1)
    have huy : u ≠ y := fun h => hRvy.2 (h ▸ hBuv.1.symm)
    by_contra hnotR
    by_cases hHxy : H.Adj x y
    · obtain ⟨H',hH',twoSwitch_adj_iff⟩ :=
        twoSwitch_isRealization hH huv hux huy hvx hvy hxy hBuv.1 hHxy hRux.2 hRvy.2
      have hsub : bluePairs G H' ⊂ bluePairs G H := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro ⟨p, q⟩ hpq
          simp only [bluePairs, Finset.mem_filter, Finset.mem_univ, true_and,
            twoSwitch_adj_iff] at hpq ⊢
          rcases hpq with ⟨⟨hno, hyes⟩, hnG⟩
          refine ⟨?_, hnG⟩
          rcases hyes with h1 | h2 | hHpq
          · exfalso
            rw [Sym2.eq_iff] at h1
            rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hnG hRux.1
            · exact hnG hRux.1.symm
          · exfalso
            rw [Sym2.eq_iff] at h2
            rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hnG hRvy.1
            · exact hnG hRvy.1.symm
          · exact hHpq
        · intro heq
          have hmem : (u, v) ∈ bluePairs G H := by
            simp only [bluePairs, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hBuv
          rw [← heq] at hmem
          simp only [bluePairs, Finset.mem_filter, Finset.mem_univ, true_and,
            twoSwitch_adj_iff] at hmem
          exact hmem.1.1 (Or.inl trivial)
      have hlt : (bluePairs G H').card < m₀ := by
        dsimp only [m₀]; rw [← hm₀]; exact Finset.card_lt_card hsub
      exact not_lt_of_ge (hmin G H' hG hH') hlt
    · have hnGxy : ¬ G.Adj x y := fun hGxy => hnotR ⟨hGxy, hHxy⟩
      obtain ⟨G',hG',twoSwitch_adj_iff⟩ :=
        twoSwitch_isRealization hG hux huv huy hvx.symm hxy hvy hRux.1 hRvy.1 hBuv.2 hnGxy
      have hsub : bluePairs G' H ⊂ bluePairs G H := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro ⟨p, q⟩ hpq
          simp only [bluePairs, Finset.mem_filter, Finset.mem_univ, true_and,
            twoSwitch_adj_iff] at hpq ⊢
          rcases hpq with ⟨hHpq, hnG'⟩
          refine ⟨hHpq, ?_⟩
          intro hGpq
          apply hnG'
          refine ⟨?_, Or.inr (Or.inr hGpq)⟩
          rintro (h1 | h2)
          · rw [Sym2.eq_iff] at h1
            rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hRux.2 hHpq
            · exact hRux.2 hHpq.symm
          · rw [Sym2.eq_iff] at h2
            rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hRvy.2 hHpq
            · exact hRvy.2 hHpq.symm
        · intro heq
          have hmem : (u, v) ∈ bluePairs G H := by
            simp only [bluePairs, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hBuv
          rw [← heq] at hmem
          simp only [bluePairs, Finset.mem_filter, Finset.mem_univ, true_and,
            twoSwitch_adj_iff] at hmem
          apply hmem.2
          refine ⟨?_, Or.inl trivial⟩
          rintro (h1 | h2)
          · rw [Sym2.eq_iff] at h1
            rcases h1 with ⟨_, h⟩ | ⟨h, _⟩
            · exact hvx h
            · exact hux h
          · rw [Sym2.eq_iff] at h2
            rcases h2 with ⟨h, _⟩ | ⟨h, _⟩
            · exact huv h
            · exact huy h
      have hlt : (bluePairs G' H).card < m₀ := by
        dsimp only [m₀]; rw [← hm₀]; exact Finset.card_lt_card hsub
      exact not_lt_of_ge (hmin G' H hG' hH) hlt
  have hle : H ≤ G := by
    intro a b hHab
    by_contra hnGab
    have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty := ⟨a, Finset.mem_univ a⟩
    obtain ⟨u, _, humax⟩ := Finset.exists_max_image Finset.univ (fun w => (redNbhd w).card) hne_univ
    have ha_blue : 1 ≤ (blueNbhd a).card := Finset.card_pos.mpr
      ⟨b, by simp [blueNbhd, hHab, hnGab]⟩
    have ha_red := hdeg_rel a
    have hu_red_ge : k + 1 ≤ (redNbhd u).card := by
      have := humax a (Finset.mem_univ a)
      omega
    have hu_blue_pos : 0 < (blueNbhd u).card := by
      have := hdeg_rel u
      omega
    obtain ⟨v, hv_mem⟩ := Finset.card_pos.mp hu_blue_pos
    have hBuv : H.Adj u v ∧ ¬ G.Adj u v := by
      simpa [blueNbhd] using hv_mem
    have hv_blue_pos : 1 ≤ (blueNbhd v).card := Finset.card_pos.mpr
      ⟨u, by simp [blueNbhd, hBuv.1.symm]; exact fun h => hBuv.2 h.symm⟩
    have hv_red_pos : 0 < (redNbhd v).card := by
      have := hdeg_rel v
      omega
    obtain ⟨y, hy_mem⟩ := Finset.card_pos.mp hv_red_pos
    have hRvy : G.Adj v y ∧ ¬ H.Adj v y := by
      simpa [redNbhd] using hy_mem
    have hy_le : (redNbhd y).card ≤ (redNbhd u).card := humax y (Finset.mem_univ y)
    have hv_not_u : v ∉ redNbhd u := by
      simp [redNbhd, hBuv.2]
    have hu_not_u : u ∉ redNbhd u := by
      simp [redNbhd]
    have huv_ne : u ≠ v := H.ne_of_adj hBuv.1
    by_cases hyu : y ∈ redNbhd u
    · have hRuy : G.Adj u y ∧ ¬ H.Adj u y := by simpa [redNbhd] using hyu
      have hsub : insert u (insert v ((redNbhd u).erase y)) ⊆ redNbhd y := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_erase] at hz
        rcases hz with rfl | rfl | ⟨hzy, hzu⟩
        · simp [redNbhd, hRuy.1.symm]; exact fun h => hRuy.2 h.symm
        · simp [redNbhd, hRvy.1.symm]; exact fun h => hRvy.2 h.symm
        · have hRuz : G.Adj u z ∧ ¬ H.Adj u z := by simpa [redNbhd] using hzu
          have hRzy := hbridge u v z y hBuv hRuz hRvy hzy
          simp [redNbhd, hRzy.1.symm]; exact fun h => hRzy.2 h.symm
      have hv_not : v ∉ (redNbhd u).erase y := fun h => hv_not_u (Finset.mem_of_mem_erase h)
      have hu_not : u ∉ insert v ((redNbhd u).erase y) := by
        simp only [Finset.mem_insert, not_or]
        exact ⟨huv_ne, fun h => hu_not_u (Finset.mem_of_mem_erase h)⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hu_not, Finset.card_insert_of_notMem hv_not,
        Finset.card_erase_of_mem hyu] at hcard
      omega
    · have hsub : insert v (redNbhd u) ⊆ redNbhd y := by
        intro z hz
        simp only [Finset.mem_insert] at hz
        rcases hz with rfl | hzu
        · simp [redNbhd, hRvy.1.symm]; exact fun h => hRvy.2 h.symm
        · have hzy : z ≠ y := fun h => hyu (h ▸ hzu)
          have hRuz : G.Adj u z ∧ ¬ H.Adj u z := by simpa [redNbhd] using hzu
          have hRzy := hbridge u v z y hBuv hRuz hRvy hzy
          simp [redNbhd, hRzy.1.symm]; exact fun h => hRzy.2 h.symm
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hv_not_u] at hcard
      omega
  exact ⟨G, H, hG, hH, hle⟩

/-! ### Transferring one unit while preserving all matching colors -/

section
variable {n k : ℕ}

theorem transfer_set {R : SimpleGraph (Fin n)}
    {M : Fin k → SimpleGraph (Fin n)} (hp : ∀ i, IsOneFactorOf (M i) Rᶜ)
    (hd : Pairwise fun i j => Disjoint (M i) (M j)) {u v : Fin n}
    (hlt : (R.neighborSet v).ncard < (R.neighborSet u).ncard) :
    ∃ S : Finset (Fin n), u ∉ S ∧ v ∉ S ∧ (R.neighborSet u ∩ (S : Set (Fin n))).ncard = 1 ∧
      (R.neighborSet v ∩ (S : Set (Fin n))).ncard = 0 ∧
      ∀ i, ((M i).neighborSet u ∩ (S : Set (Fin n))).ncard =
        ((M i).neighborSet v ∩ (S : Set (Fin n))).ncard := by
  classical
  choose a ha hu using fun i z => (hp i).2 z
  have hinj (z : Fin n) : Function.Injective (fun i => a i z) := by
    intro i j he
    by_contra hn
    change a i z = a j z at he
    exact SimpleGraph.disjoint_left.mp (hd hn) _ _ (ha i z) (he.symm ▸ ha j z)
  have havoid (i : Fin k) (z : Fin n) : ¬ R.Adj z (a i z) :=
    ((R.compl_adj _ _).mp ((hp i).1 (ha i z))).2
  let A := (R.neighborFinset u).erase v
  let B := (R.neighborFinset v).erase u
  let T := (univ.erase u).erase v
  have ht (x : Fin n) : x ∈ T ↔ x ≠ v ∧ x ≠ u := by simp [T]
  have hat : A ⊆ T := by
    intro w hw
    obtain ⟨hwv, hw⟩ := mem_erase.mp hw
    exact (ht w).mpr ⟨hwv, (R.ne_of_adj ((R.mem_neighborFinset u w).mp hw)).symm⟩
  have hsize : B.card < A.card := by
    rw [← R.coe_neighborFinset v, Set.ncard_coe_finset, ← R.coe_neighborFinset u,
      Set.ncard_coe_finset] at hlt
    by_cases h : R.Adj u v
    · have a₁ : v ∈ R.neighborFinset u := (R.mem_neighborFinset _ _).mpr h
      have b₁ : u ∈ R.neighborFinset v := (R.mem_neighborFinset _ _).mpr h.symm
      dsimp only [A,B]
      rw [card_erase_of_mem b₁, card_erase_of_mem a₁]
      have := card_pos.mpr ⟨u,b₁⟩
      omega
    have h' : ¬ R.Adj v u := fun e => h e.symm
    simpa [B, A, erase_eq_of_notMem (show v ∉ R.neighborFinset u by simpa using h),
      erase_eq_of_notMem (show u ∉ R.neighborFinset v by simpa using h')] using hlt
  have hta (i : Fin k) (h : a i v ∈ T) : a i u ∈ T := by
    refine (ht _).mpr ⟨?_, (ha i u).ne.symm⟩
    intro he
    have hu' : (M i).Adj v u := by simpa [he] using (ha i u).symm
    exact ((ht _).mp h).2 (hu i v u hu').symm
  obtain ⟨S, hs, hA, hB, hm⟩ := switch_chain T A B (fun i => a i u) (fun i => a i v)
    hat hsize (fun i => by simp [A, havoid]) (fun i => by simp [B, havoid])
    (hinj u) (hinj v) hta
  have hsu : u ∉ S := fun h => ((ht _).mp (hs h)).2 rfl
  have hsv : v ∉ S := fun h => ((ht _).mp (hs h)).1 rfl
  refine ⟨S, hsu, hsv, ?_, ?_, ?_⟩
  · have he : R.neighborSet u ∩ (S : Set (Fin n)) = ↑(S ∩ A) := by
      ext w
      by_cases hw : w ∈ S
      · simp [hw, A, ((ht _).mp (hs hw)).1]
      simp [hw]
    rw [he, Set.ncard_coe_finset, hA]
  · have he : R.neighborSet v ∩ (S : Set (Fin n)) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro w ⟨hw,hsw⟩
      exact Finset.disjoint_left.mp hB hsw
        (mem_erase.mpr ⟨((ht _).mp (hs hsw)).2, (R.mem_neighborFinset _ _).mpr hw⟩)
    rw [he, Set.ncard_empty]
  intro i
  have aux (z : Fin n) : (M i).neighborSet z = {a i z} := by
    ext w
    exact ⟨hu i z w, fun he => by rw [Set.mem_singleton_iff.mp he]; exact ha i z⟩
  rw [aux u, aux v]
  by_cases haS : a i u ∈ S
  · have hbS := (hm i).mp haS
    simp [Set.singleton_inter_of_mem, haS, hbS]
  have hbS := mt (hm i).mpr haS
  simp [Set.singleton_inter_of_notMem, haS, hbS]

/-- Two-vertex color transfer. The argument in LTS note 2469005 is
implemented via alternating chains of endpoints, without a path datatype. -/
theorem transfer {r d : Fin n → ℕ} {u v : Fin n}
    (h₀ : r v < r u) (h₁ : r u = d u + 1) (h₂ : r v + 1 = d v)
    (h₃ : ∀ z, z ≠ u → z ≠ v → r z = d z)
    (h : ∃ R, IsRealization R r ∧ HasDisjointOneFactors Rᶜ k) :
    ∃ R, IsRealization R d ∧ HasDisjointOneFactors Rᶜ k := by
  obtain ⟨R,hR,M,hM,hD⟩ := h
  obtain ⟨S,hu,hv,ha,hb,hm⟩ := transfer_set hM hD
    (show (R.neighborSet v).ncard < (R.neighborSet u).ncard by rw [hR v,hR u]; exact h₀)
  obtain ⟨F,_,hd,ho,hl,hr⟩ := row_switch S hu hv
  refine ⟨F R, ?_, fun i => F (M i), ?_, fun _ _ hij => hd _ _ (hD hij)⟩
  · intro z
    by_cases hzu : z = u
    · subst z
      have hz := hl R
      rw [ha,hb,hR u] at hz
      omega
    by_cases hzv : z = v
    · subst z
      have hz := hr R
      rw [ha,hb,hR v] at hz
      omega
    rw [ho _ z hzu hzv, hR, h₃ z hzu hzv]
  intro i
  refine ⟨?_, ?_⟩
  · have he : Disjoint (M i) R := SimpleGraph.disjoint_left.mpr
      (fun _ _ h => ((R.compl_adj _ _).mp ((hM i).1 h)).2)
    intro x y hxy
    exact ((F R).compl_adj x y).mpr ⟨hxy.ne, SimpleGraph.disjoint_left.mp (hd _ _ he) _ _ hxy⟩
  intro z
  have hq : ((F (M i)).neighborSet z).ncard = ((M i).neighborSet z).ncard := by
    by_cases hzu : z = u
    · subst z
      have h' := hl (M i)
      rw [hm] at h'
      exact Nat.add_right_cancel h'
    by_cases hzv : z = v
    · subst z
      have h' := hr (M i)
      rw [hm] at h'
      exact Nat.add_right_cancel h'
    exact ho _ _ hzu hzv
  obtain ⟨w,hw,hw'⟩ := (hM i).2 z
  have hw₀ : (M i).neighborSet z = {w} := by
    ext t
    exact ⟨hw' t, fun he => by rw [Set.mem_singleton_iff.mp he]; exact hw⟩
  rw [hw₀, Set.ncard_singleton, Set.ncard_eq_one] at hq
  obtain ⟨t,ht⟩ := hq
  simp only [← SimpleGraph.mem_neighborSet, ht, Set.mem_singleton_iff]
  exact ⟨t,rfl,fun _ h => h⟩

end

/-! ### The two objectives -/

section
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A directed switch strictly decreases the sum of the products of the
endpoint labels. The sum ranges over ordered pairs. -/
theorem weight_switch (w : V → ℤ) {u v x y : V}
    (h₁ : w u < w v) (h₂ : w x < w y) (hux : u ≠ x) (huy : u ≠ y) (hvx : v ≠ x) (hvy : v ≠ y)
    (W U : SimpleGraph V) (hax : W.Adj u x) (hay : ¬ W.Adj u y)
    (hbx : ¬ W.Adj v x) (hby : W.Adj v y)
    (hf : ∀ p q, U.Adj p q ↔
        W.Adj (if q ∈ ({x,y} : Finset V) then Equiv.swap u v p else p)
          (if p ∈ ({x,y} : Finset V) then Equiv.swap u v q else q)) :
    (∑ p : V, ∑ q : V, if U.Adj p q then w p * w q else 0) <
    (∑ p : V, ∑ q : V, if W.Adj p q then w p * w q else 0) := by
  have huv : u ≠ v := fun he => h₁.ne (congrArg w he)
  have hxy : x ≠ y := fun he => h₂.ne (congrArg w he)
  let d := fun (a b p : V) => (if p = a then w a else 0) - (if p = b then w b else 0)
  have ds (a b : V) : ∑ p, d a b p = w a - w b := by simp [d, Finset.sum_sub_distrib]
  have hxa := hax.symm
  have hya : ¬ W.Adj y u := fun e => hay e.symm
  have hxb : ¬ W.Adj x v := fun e => hbx e.symm
  have hyb := hby.symm
  have hd (p q : V) :
      (if W.Adj p q then w p * w q else 0) - (if U.Adj p q then w p * w q else 0) =
        d u v p * d x y q + d x y p * d u v q := by
    simp only [hf, mem_insert, mem_singleton, Equiv.swap_apply_def, d]
    by_cases hp : p = u ∨ p = v ∨ p = x ∨ p = y
    · rcases hp with rfl | rfl | rfl | rfl <;> grind
    push Not at hp
    obtain ⟨pu,pv,px,py⟩ := hp
    simp [pu,pv,px,py]
  apply sub_pos.mp
  rw [← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, hd, Finset.sum_add_distrib, ← Finset.mul_sum, ds]
  rw [← Finset.sum_mul, ← Finset.sum_mul, ds, ds]
  exact add_pos (mul_pos_of_neg_of_neg (sub_neg.mpr h₁) (sub_neg.mpr h₂))
    (mul_pos_of_neg_of_neg (sub_neg.mpr h₂) (sub_neg.mpr h₁))

/-- Strict convexity rules out even a single upward transfer. -/
theorem spread_lt {r s : V → ℕ} {u v : V} (huv : u ≠ v)
    (h : r v ≤ r u) (h₁ : s u = r u + 1) (h₂ : s v + 1 = r v)
    (h₃ : ∀ z, z ≠ u → z ≠ v → s z = r z) :
    ∑ z, r z ^ 2 < ∑ z, s z ^ 2 := by
  let T : Finset V := {u,v}
  have he : ∑ z ∈ univ \ T, r z ^ 2 = ∑ z ∈ univ \ T, s z ^ 2 := by
    refine Finset.sum_congr rfl ?_
    intro z hz
    have ht : z ≠ u ∧ z ≠ v := by simpa [T] using (mem_sdiff.mp hz).2
    rw [h₃ _ ht.1 ht.2]
  rw [← sum_sdiff (subset_univ T), ← sum_sdiff (subset_univ T) (f := fun z => s z ^ 2), he]
  simp only [T, Finset.sum_pair huv, add_lt_add_iff_left]
  nlinarith

end

section
open scoped Classical
variable {n k : ℕ}

theorem pair_red {R : SimpleGraph (Fin n)} {u x y : Fin n} (hx : ¬ R.Adj u x) :
    (R.neighborSet u ∩ (↑({x,y} : Finset (Fin n)) : Set (Fin n))).ncard =
      if R.Adj u y then 1 else 0 := by
  by_cases hy : R.Adj u y
  · rw [if_pos hy, Finset.pair_comm]
    exact pair_count R hy hx
  have he : R.neighborSet u ∩ (↑({x,y} : Finset (Fin n)) : Set (Fin n)) = ∅ := by
    ext z
    simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet, mem_coe,
      mem_insert, mem_singleton, Set.notMem_empty]
    grind
  rw [he, Set.ncard_empty, if_neg hy]

/-- The two objectives work together. The last hypothesis chooses which
of the two pairs of rows to exchange, so that a red unit can only move
towards a vertex with at least as much red degree. -/
theorem no_switch {r : Fin n → ℕ} (w : Fin n → ℤ)
    (hw : ∀ i j, w i < w j → r j ≤ r i)
    (R W : SimpleGraph (Fin n)) (hR : IsRealization R r)
    (hW : IsRealization W (fun _ => k)) (hd : Disjoint R W)
    (hbad : ¬ ∃ G, IsRealization G r ∧ HasDisjointOneFactors Gᶜ k)
    (hmax : ∀ (G U : SimpleGraph (Fin n)) (s : Fin n → ℕ), IsRealization G s →
      IsRealization U (fun _ => k) → Disjoint G U →
      (¬ ∃ H, IsRealization H s ∧ HasDisjointOneFactors Hᶜ k) →
      ∑ z, s z ^ 2 ≤ ∑ z, r z ^ 2)
    (hmin : ∀ G U, IsRealization G r → IsRealization U (fun _ => k) → Disjoint G U →
      (∑ p, ∑ q, if W.Adj p q then w p * w q else 0) ≤
      (∑ p, ∑ q, if U.Adj p q then w p * w q else 0))
    {u v x y : Fin n} (h₁ : w u < w v) (h₂ : w x < w y)
    (huy : u ≠ y) (hvx : v ≠ x)
    (hax : W.Adj u x) (hay : ¬ W.Adj u y)
    (hbx : ¬ W.Adj v x) (hby : W.Adj v y)
    (hc : R.Adj u y → R.Adj v x) : False := by
  have huv : u ≠ v := fun e => h₁.ne (congrArg w e)
  let S : Finset (Fin n) := {x,y}
  have hu : u ∉ S := by simp [S,hax.ne,huy]
  have hv : v ∉ S := by simp [S,hvx,hby.ne]
  obtain ⟨F,hf,hd',ho,hl,hr⟩ := row_switch S hu hv
  have hW' : IsRealization (F W) (fun _ => k) :=
    fun z => (switch_regular W hax hay hbx hby ho hl hr z).trans (hW z)
  let s := fun z => ((F R).neighborSet z).ncard
  have hs : IsRealization (F R) s := fun _ => rfl
  have hs' (z : Fin n) (hz : z ≠ u) (hz' : z ≠ v) : s z = r z :=
    (ho R _ hz hz').trans (hR z)
  have ha : ¬ R.Adj u x := fun h => SimpleGraph.disjoint_left.mp hd _ _ h hax
  have hb : ¬ R.Adj v y := fun h => SimpleGraph.disjoint_left.mp hd _ _ h hby
  have ca := pair_red (y := y) ha
  have cb := pair_red (y := x) hb
  rw [Finset.pair_comm] at cb
  have hl' := hl R
  have hr' := hr R
  dsimp only [S] at hl' hr'
  rw [ca,cb,hR u,hs u] at hl'
  rw [ca,cb,hR v,hs v] at hr'
  have he : s = r ∨ s u = r u + 1 ∧ s v + 1 = r v := by
    by_cases hu' : s u = r u
    · left
      funext z
      by_cases hz : z = u
      · exact hz.symm ▸ hu'
      by_cases hz' : z = v
      · subst z; omega
      exact hs' _ hz hz'
    right
    split_ifs at hl' hr' <;> first | omega | contradiction | grind
  rcases he with he | ⟨h₃,h₄⟩
  · have hFR : IsRealization (F R) r := he ▸ hs
    exact (weight_switch w h₁ h₂ hax.ne huy hvx hby.ne W (F W) hax hay hbx hby
      (hf W)).not_ge (hmin _ _ hFR hW' (hd' _ _ hd))
  have h₅ := hw u v h₁
  have h₆ : s v < s u := by omega
  have ht := hmax _ _ s hs hW' (hd' _ _ hd)
    (fun h => hbad (transfer h₆ h₃ h₄ hs' h))
  exact (spread_lt huv h₅ h₃ h₄ hs').not_ge ht

end

/-- Every failure of the packing conjecture gives an ordered regular
graph, of the very same order and degree, that is maximal in the Bruhat
graph order and admits no one-factorization. -/
theorem obstruction {n k : ℕ} {G U : SimpleGraph (Fin n)}
    {d : Fin n → ℕ} (hG : IsRealization G d) (hU : IsRealization U (fun _ => k))
    (hd : Disjoint G U)
    (hb : ¬ ∃ H, IsRealization H d ∧ HasDisjointOneFactors Hᶜ k) :
    ∃ (W : SimpleGraph (Fin n)) (e : Equiv.Perm (Fin n)),
      IsRealization W (fun _ => k) ∧ ¬ HasDisjointOneFactors W k ∧
      ∀ u v x y, e u < e v → e x < e y → u ≠ y → v ≠ x →
        W.Adj u x → W.Adj v y → W.Adj u y ∨ W.Adj v x := by
  classical
  let D := fun H : SimpleGraph (Fin n) => fun i => (H.neighborSet i).ncard
  let S := univ.filter fun H : SimpleGraph (Fin n) =>
    (∃ W, IsRealization W (fun _ => k) ∧ Disjoint H W) ∧
      ¬ ∃ A, IsRealization A (D H) ∧ HasDisjointOneFactors Aᶜ k
  have hs : G ∈ S := by
    have hg : D G = d := funext hG
    exact mem_filter.mpr ⟨mem_univ _, ⟨U,hU,hd⟩, by rw [hg]; exact hb⟩
  obtain ⟨R₀,hR₀,hm⟩ := exists_max_image S (fun A => ∑ z, D A z ^ 2) ⟨G,hs⟩
  let r := D R₀
  obtain ⟨⟨W₀,hW₀,hd₀⟩,hbad⟩ := (mem_filter.mp hR₀).2
  have hmax (A B : SimpleGraph (Fin n)) (s : Fin n → ℕ) (ha : IsRealization A s)
      (hw : IsRealization B (fun _ => k)) (hd : Disjoint A B)
      (hb : ¬ ∃ H, IsRealization H s ∧ HasDisjointOneFactors Hᶜ k) :
      ∑ z, s z ^ 2 ≤ ∑ z, r z ^ 2 := by
    have he : D A = s := funext ha
    have h := hm A (mem_filter.mpr ⟨mem_univ _, ⟨B,hw,hd⟩, by rw [he]; exact hb⟩)
    rw [he] at h
    exact h
  let f := fun i => -(r i : ℤ)
  let e := (Tuple.sort f).symm
  let w := fun i => ((e i).val : ℤ)
  have hw (i j : Fin n) (h : w i < w j) : r j ≤ r i := by
    have hij : e i < e j := Int.ofNat_lt.mp h
    have ht := Tuple.monotone_sort f hij.le
    simp only [Function.comp_apply, e, Equiv.apply_symm_apply] at ht
    simpa [f] using ht
  let T := univ.filter fun W : SimpleGraph (Fin n) =>
    IsRealization W (fun _ => k) ∧ ∃ A, IsRealization A r ∧ Disjoint A W
  have ht : W₀ ∈ T := mem_filter.mpr ⟨mem_univ _,hW₀,R₀,fun _ => rfl,hd₀⟩
  let cost := fun W : SimpleGraph (Fin n) => ∑ p, ∑ q, if W.Adj p q then w p * w q else 0
  obtain ⟨W,hwt,hmin⟩ := exists_min_image T cost ⟨W₀,ht⟩
  obtain ⟨hW,R,hR,hdis⟩ := (mem_filter.mp hwt).2
  have least (A B : SimpleGraph (Fin n)) (ha : IsRealization A r)
      (hb : IsRealization B (fun _ => k)) (h : Disjoint A B) : cost W ≤ cost B :=
    hmin B (mem_filter.mpr ⟨mem_univ _,hb,A,ha,h⟩)
  refine ⟨W,e,hW,?_,?_⟩
  · rintro ⟨M,hM,hD⟩
    refine hbad ⟨R,hR,M,fun i => ⟨?_,(hM i).2⟩,hD⟩
    intro x y hxy
    exact (R.compl_adj _ _).mpr
      ⟨hxy.ne, SimpleGraph.disjoint_left.mp hdis.symm _ _ ((hM i).1 hxy)⟩
  intro u v x y huv hxy huy hvx hax hby
  by_contra! hc
  obtain ⟨hay,hbx⟩ := hc
  have hw₁ : w u < w v := Int.ofNat_lt.mpr huv
  have hw₂ : w x < w y := Int.ofNat_lt.mpr hxy
  by_cases h : R.Adj u y → R.Adj v x
  · exact no_switch w hw R W hR hW hdis hbad hmax least
      hw₁ hw₂ huy hvx hax hay hbx hby h
  exact no_switch w hw R W hR hW hdis hbad hmax least hw₂ hw₁
    hvx.symm huy.symm hax.symm (fun e => hbx e.symm) (fun e => hay e.symm) hby.symm
    (fun hx => (h (fun _ => hx.symm)).elim)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d32f6e81f219d3c62a45f508d14aded44ebbe549/reductions/arxiv-2204.04299.R1.lean#L15-L31 (via LTS Wiki)
private theorem union_factor_degree {n k : ℕ} (M : Fin k → SimpleGraph (Fin n))
    (hM : ∀ i v, ∃! w, (M i).Adj v w)
    (hdis : Pairwise fun i j => Disjoint (M i) (M j)) (v : Fin n) :
    ((⨆ i, M i).neighborSet v).ncard = k := by
  have hone (i : Fin k) : ((M i).neighborSet v).ncard = 1 := by
    obtain ⟨w, hw, hu⟩ := hM i v
    have hs : (M i).neighborSet v = {w} := by
      ext x
      rw [Set.mem_singleton_iff]
      change (M i).Adj v x ↔ x = w
      exact ⟨hu x, fun hx => hx.symm ▸ hw⟩
    simp [hs]
  rw [SimpleGraph.neighborSet_iSup, Set.ncard_iUnion_of_finite]
  · simp [hone, finsum_eq_sum_of_fintype]
  · exact fun _ => Set.toFinite _
  · intro i j hij
    exact SimpleGraph.disjoint_neighborSet.mpr (hdis hij) v

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d32f6e81f219d3c62a45f508d14aded44ebbe549/reductions/arxiv-2204.04299.R1.lean#L34-L49 (via LTS Wiki)
private theorem delete_factors {n k : ℕ} {d : Fin n → ℕ} {G : SimpleGraph (Fin n)}
    (hG : IsRealization G d) (h : HasDisjointOneFactors G k) :
    (∀ v, k ≤ d v) ∧ IsGraphic (fun v => d v - k) := by
  obtain ⟨M, hM, hdis⟩ := h
  let U : SimpleGraph (Fin n) := ⨆ i, M i
  have hle : U ≤ G := iSup_le fun i => (hM i).1
  have hcard (v : Fin n) : (U.neighborSet v).ncard = k :=
    union_factor_degree M (fun i => (hM i).2) hdis v
  have hcount (v : Fin n) : ((G \ U).neighborSet v).ncard + k = d v := by
    rw [SimpleGraph.neighborSet_sdiff, ← hcard v, ← hG v]
    exact Set.ncard_sdiff_add_ncard_of_subset (fun _ hw => hle hw)
  refine ⟨fun v => by have := hcount v; omega, ⟨G \ U, ?_⟩⟩
  intro v
  change ((G \ U).neighborSet v).ncard = d v - k
  have := hcount v
  omega

/-- Combine a red realization with the union of the matching colors. -/
theorem finish_pack {n k : ℕ} {d : Fin n → ℕ} (hd : ∀ i, k ≤ d i)
    (h : ∃ R, IsRealization R (fun i => d i - k) ∧ HasDisjointOneFactors Rᶜ k) :
    ∃ G, IsRealization G d ∧ HasDisjointOneFactors G k := by
  obtain ⟨R,hR,M,hm,hdis⟩ := h
  let U := ⨆ i, M i
  have hle : U ≤ Rᶜ := iSup_le fun i => (hm i).1
  have hd' : Disjoint U R := SimpleGraph.disjoint_left.mpr
    (fun _ _ h => ((R.compl_adj _ _).mp (hle h)).2)
  refine ⟨U ⊔ R, ?_, M, fun i => ⟨?_,(hm i).2⟩, hdis⟩
  · intro i
    have hU : (U.neighborSet i).ncard = k :=
      union_factor_degree M (fun j => (hm j).2) hdis i
    rw [SimpleGraph.neighborSet_sup,
      Set.ncard_union_eq (SimpleGraph.disjoint_neighborSet.mpr hd' i), hR, hU]
    exact Nat.add_sub_of_le (hd i)
  exact le_sup_of_le_left (le_iSup M i)

/-- It suffices to color the regular ordered graphs. No conditions on
an ambient degree list enter that purely graph-theoretic task. -/
theorem pack_of_colors {n : ℕ} (d : Fin n → ℕ) (hg : IsGraphic d)
    (k : ℕ) (colors : 2 ≤ k → ∀ (W : SimpleGraph (Fin n)) (e : Equiv.Perm (Fin n)),
      IsRealization W (fun _ => k) →
      (∀ u v x y, e u < e v → e x < e y → u ≠ y → v ≠ x →
        W.Adj u x → W.Adj v y → W.Adj u y ∨ W.Adj v x) →
      HasDisjointOneFactors W k) :
    (∃ G, IsRealization G d ∧ HasDisjointOneFactors G k) ↔
      ((∀ i, k ≤ d i) ∧ IsGraphic fun i => d i - k) := by
  refine ⟨fun ⟨_,hG,hM⟩ => delete_factors hG hM, ?_⟩
  rintro ⟨hd,hr⟩
  by_cases hk : k = 0
  · subst k
    obtain ⟨G,hG⟩ := hg
    exact ⟨G,hG,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun {i} => Fin.elim0 i⟩
  obtain ⟨G,R,hG,hR,hle⟩ := kundu_k_factor (Nat.pos_of_ne_zero hk) hd hg hr
  have hd' : Disjoint R (G \ R) := SimpleGraph.disjoint_left.mpr fun _ _ hr h => h.2 hr
  have hw : IsRealization (G \ R) (fun _ => k) := by
    intro z
    rw [SimpleGraph.neighborSet_sdiff]
    have h := Set.ncard_sdiff_add_ncard_of_subset
      (show R.neighborSet z ⊆ G.neighborSet z from fun _ h => hle h)
    rw [hG z, hR z] at h
    dsimp only at h ⊢
    have := hd z
    omega
  by_cases hk' : k = 1
  · subst k
    refine ⟨G,hG,fun _ => G \ R, fun _ => ⟨fun _ _ h => h.1, ?_⟩, ?_⟩
    · intro z
      obtain ⟨t,ht⟩ := Set.ncard_eq_one.mp (hw z)
      simp only [← SimpleGraph.mem_neighborSet, ht, Set.mem_singleton_iff]
      exact ⟨t,rfl,fun _ h => h⟩
    exact fun i j h => (h (Subsingleton.elim i j)).elim
  apply finish_pack hd
  by_contra hb
  obtain ⟨W,e,hW,hno,hp⟩ := obstruction hR hw hd' hb
  exact hno (colors (by omega) W e hW hp)

theorem suffices_bruhat (colors :
    ∀ n : ℕ, Even n → ∀ k : ℕ, 2 ≤ k → ∀ (W : SimpleGraph (Fin n)) (e : Equiv.Perm (Fin n)),
      IsRealization W (fun _ => k) →
      (∀ u v x y, e u < e v → e x < e y → u ≠ y → v ≠ x →
        W.Adj u x → W.Adj v y → W.Adj u y ∨ W.Adj v x) →
      HasDisjointOneFactors W k) : type_of% @OMA.S_arxiv_2204_04299.main := by
  intro n he d hg k
  exact pack_of_colors d hg k (colors n he k)

/-! ### Regular bipartite graphs and the small degrees -/

open SimpleGraph

theorem prepend_factor {n k : ℕ} {G P : SimpleGraph (Fin n)} (hp : IsOneFactorOf P G)
    (h : HasDisjointOneFactors (G \ P) k) : HasDisjointOneFactors G (k+1) := by
  obtain ⟨F,hF,hd⟩ := h
  have hle : G \ P ≤ G := fun _ _ h => h.1
  have hdis (i : Fin k) : Disjoint P (F i) := SimpleGraph.disjoint_left.mpr
    fun _ _ h h' => ((hF i).1 h').2 h
  refine ⟨Fin.cons P F,?_,pairwise_fin_succ_iff.mpr ⟨?_,?_,?_⟩⟩
  · exact Fin.cases hp fun i => ⟨(hF i).1.trans hle,(hF i).2⟩
  · exact fun i => (hdis i).symm
  · exact hdis
  exact hd

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d32f6e81f219d3c62a45f508d14aded44ebbe549/reductions/arxiv-1810.06660.R1.H2.R2.lean#L405-L438 (via LTS Wiki)
theorem regular_bipartite_match {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 0 < k)
    (hreg : ∀ v, G.degree v = k) (hbip : G.Colorable 2) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  classical
  obtain ⟨p, q, hpq⟩ := IsBipartite.exists_isBipartiteWith hbip
  refine exists_isPerfectMatching_of_forall_ncard_le hpq fun S => ?_
  let T : Set V := ⋃ v ∈ S, G.neighborSet v
  let A := S.toFinset
  let B := T.toFinset
  have lhs : ∑ v ∈ A, (B.filter (G.Adj v)).card = A.card * k := by
    apply Finset.sum_const_nat
    intro v hv
    have eq : B.filter (G.Adj v) = G.neighborFinset v := by
      ext w
      simp only [Finset.mem_filter, mem_neighborFinset]
      refine ⟨And.right, fun hvw => ⟨?_, hvw⟩⟩
      exact Set.mem_toFinset.mpr (Set.mem_iUnion₂.mpr ⟨v, Set.mem_toFinset.mp hv, hvw⟩)
    rw [eq, card_neighborFinset_eq_degree, hreg]
  have rhs : ∑ w ∈ B, (A.filter (fun v => G.Adj v w)).card ≤ B.card * k := by
    rw [← Finset.sum_const_nat (s := B) (f := fun _ => k) (fun _ _ => rfl)]
    apply Finset.sum_le_sum
    intro w _
    rw [← hreg w, ← card_neighborFinset_eq_degree]
    apply Finset.card_le_card
    intro v hv
    exact (G.mem_neighborFinset w v).mpr (Finset.mem_filter.mp hv).2.symm
  have swap : ∑ v ∈ A, (B.filter (G.Adj v)).card =
      ∑ w ∈ B, (A.filter (fun v => G.Adj v w)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have card_le := Nat.le_of_mul_le_mul_right (lhs.ge.trans (swap.le.trans rhs)) hk
  change S.ncard ≤ T.ncard
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
  exact card_le

/-- A regular bipartite graph decomposes into spanning matchings. -/
theorem bip_factors {n k : ℕ} (G : SimpleGraph (Fin n))
    (hG : IsRealization G (fun _ => k)) (hb : G.Colorable 2) :
    HasDisjointOneFactors G k := by
  classical
  induction k generalizing G with
  | zero => exact ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun {i} => Fin.elim0 i⟩
  | succ k ih =>
    have hdeg (v : Fin n) : G.degree v = k + 1 := by
      rw [← card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, G.coe_neighborFinset]
      exact hG v
    obtain ⟨P,hP⟩ := regular_bipartite_match G (Nat.succ_pos k) hdeg hb
    let M := P.spanningCoe
    have hm : IsOneFactorOf M G :=
      ⟨P.spanningCoe_le, Subgraph.isPerfectMatching_iff.mp hP⟩
    have hrest : IsRealization (G \ M) (fun _ => k) := by
      intro v
      rw [neighborSet_sdiff]
      have h := Set.ncard_sdiff_add_ncard_of_subset
        (show M.neighborSet v ⊆ G.neighborSet v from fun _ h => hm.1 h)
      obtain ⟨w,hw,hw'⟩ := hm.2 v
      have he : M.neighborSet v = {w} := by
        ext t
        exact ⟨hw' t, fun ht => by rw [Set.mem_singleton_iff.mp ht]; exact hw⟩
      have hc : (M.neighborSet v).ncard = 1 := by rw [he,Set.ncard_singleton]
      rw [hc,hG v] at h
      exact Nat.add_right_cancel h
    have hle : G \ M ≤ G := fun _ _ h => h.1
    obtain ⟨F,hF,hd⟩ := ih _ hrest (hb.mono_left hle)
    exact prepend_factor hm ⟨F,hF,hd⟩

section
open scoped Classical
variable {n k : ℕ}

/-- If the two halves of the order have equal size, either both induce
edges or neither does. -/
theorem both_halves (W : SimpleGraph (Fin n)) (hW : IsRealization W (fun _ => k))
    (A : Finset (Fin n)) (hc : A.card = Aᶜ.card) :
    (∃ x ∈ A, ∃ y ∈ A, W.Adj x y) ↔ ∃ x ∈ Aᶜ, ∃ y ∈ Aᶜ, W.Adj x y := by
  let E := fun (S T : Finset (Fin n)) => ∑ x ∈ S, ∑ y ∈ T, if W.Adj x y then (1 : ℕ) else 0
  have hs (S T : Finset (Fin n)) : E S T = E T S := by
    unfold E
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [W.adj_comm j i]
  have ha (S : Finset (Fin n)) : E S S + E S Sᶜ = S.card * k := by
    unfold E
    rw [← sum_add_distrib]
    apply Finset.sum_const_nat
    intro i _
    rw [sum_add_sum_compl, ← sum_filter]
    have h : univ.filter (W.Adj i) = W.neighborFinset i := by ext; simp
    rw [h, sum_const, smul_eq_mul, mul_one, ← Set.ncard_coe_finset, W.coe_neighborFinset]
    exact hW i
  have he : E A A = E Aᶜ Aᶜ := by
    have a := ha A
    have b := ha Aᶜ
    rw [compl_compl, hs Aᶜ A, ← hc] at b
    exact Nat.add_right_cancel (a.trans b.symm)
  have hpos (S : Finset (Fin n)) :
      (∃ x ∈ S, ∃ y ∈ S, W.Adj x y) ↔ E S S ≠ 0 := by
    unfold E
    simp
  rw [hpos,hpos,he]

theorem cut_edges (he : Even n) (W : SimpleGraph (Fin n))
    (hW : IsRealization W (fun _ => k)) (e : Equiv.Perm (Fin n)) (hn : ¬ W.Colorable 2) :
    ∃ A : Finset (Fin n), A.card = Aᶜ.card ∧
      (∀ i ∈ A, ∀ j ∈ Aᶜ, e i < e j) ∧
      (∃ u ∈ A, ∃ v ∈ A, W.Adj u v) ∧ (∃ x ∈ Aᶜ, ∃ y ∈ Aᶜ, W.Adj x y) := by
  obtain ⟨m,hm⟩ := he
  let A := univ.filter fun i => (e i).val < m
  have ha (i : Fin n) : i ∈ A ↔ (e i).val < m := by simp [A]
  have ht (i : Fin n) : i ∈ Aᶜ ↔ m ≤ (e i).val := by simp [ha]
  have ha' : A.card = m := by
    let f : Fin m → Fin n := fun i => e.symm ⟨i.val,by omega⟩
    have hi : Function.Injective f := by
      intro i j hij
      apply Fin.ext
      exact congrArg (fun y : Fin n => y.val) (e.symm.injective hij)
    have hA : A = univ.image f := by
      ext x
      rw [ha,mem_image]
      constructor
      · intro hx
        exact ⟨⟨(e x).val,hx⟩,mem_univ _,e.symm_apply_apply x⟩
      rintro ⟨i,_,rfl⟩
      simp [f]
    rw [hA,card_image_of_injective _ hi,card_univ,Fintype.card_fin]
  have hc : A.card = Aᶜ.card := by rw [card_compl,ha',Fintype.card_fin]; omega
  have hboth := both_halves W hW A hc
  have hh : ∃ u ∈ A, ∃ v ∈ A, W.Adj u v := by
    by_contra h
    have h' := mt hboth.mpr h
    apply hn
    refine ⟨SimpleGraph.Coloring.mk (fun z => if z ∈ A then 0 else 1) ?_⟩
    intro x y hxy
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · exact (h ⟨_,hx,_,hy,hxy⟩).elim
    · simp [hx,hy]
    · simp [hx,hy]
    exact (h' ⟨_,mem_compl.mpr hx,_,mem_compl.mpr hy,hxy⟩).elim
  exact ⟨A,hc,fun _ hi _ hj => Nat.lt_of_lt_of_le ((ha _).mp hi) ((ht _).mp hj),
    hh,hboth.mp hh⟩

end

section
variable {n k : ℕ}

theorem three_neighbors {G : SimpleGraph (Fin n)}
    (hG : IsRealization G (fun _ => k)) (hk : k ≤ 3)
    {a b c d : Fin n} (hb : G.Adj a b) (hc : G.Adj a c) (hd : G.Adj a d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    k = 3 ∧ ∀ z, G.Adj a z → z = b ∨ z = c ∨ z = d := by
  classical
  let T : Finset (Fin n) := {b,c,d}
  have hs : T ⊆ G.neighborFinset a := by
    intro z hz
    simp only [T,mem_insert,mem_singleton] at hz
    rw [SimpleGraph.mem_neighborFinset]
    rcases hz with rfl | rfl | rfl <;> assumption
  have ht : T.card = 3 := by simp [T,hbc,hbd,hcd]
  have hg : (G.neighborFinset a).card = k := by
    rw [← Set.ncard_coe_finset,G.coe_neighborFinset]
    exact hG a
  have he := eq_of_subset_of_card_le hs (by omega)
  rw [he] at ht
  refine ⟨by omega,?_⟩
  intro z hz
  have hm : z ∈ T := he.symm ▸ (G.mem_neighborFinset _ _).mpr hz
  simpa [T] using hm

/-- When the low endpoint u sees both endpoints of a high internal edge,
degree at most three forces that edge to be the only internal high edge. -/
theorem high_unique {G : SimpleGraph (Fin n)} (hG : IsRealization G (fun _ => k))
    (hk : k ≤ 3) {w : Fin n → ℤ} (hi : Function.Injective w)
    (hp : ∀ i j p q, w i < w j → w p < w q → i ≠ q → j ≠ p →
      G.Adj i p → G.Adj j q → G.Adj i q ∨ G.Adj j p)
    {A : Finset (Fin n)} (ha : ∀ i ∈ A, ∀ j ∈ Aᶜ, w i < w j)
    {u v x y : Fin n} (hu : u ∈ A) (hv : v ∈ A) (hx : x ∈ Aᶜ) (hy : y ∈ Aᶜ)
    (huv : G.Adj u v) (hxy : G.Adj x y) (hux : G.Adj u x) (huy : G.Adj u y) :
    k = 3 ∧ ∀ z ∈ Aᶜ, z ≠ x → z ≠ y → ∀ t ∈ Aᶜ, ¬ G.Adj z t := by
  have hn {a b : Fin n} (ha : a ∈ A) (hb : b ∈ Aᶜ) : a ≠ b :=
    fun e => mem_compl.mp hb (e ▸ ha)
  obtain ⟨h3,hs⟩ := three_neighbors hG hk huv hux huy (hn hv hx) (hn hv hy) hxy.ne
  have hu' {z : Fin n} (hz : z ∈ Aᶜ) (hzx : z ≠ x) (hzy : z ≠ y) : ¬ G.Adj u z := by
    intro h
    exact (hs _ h).elim (hn hv hz).symm (fun h => h.elim hzx hzy)
  have cross {a b : Fin n} (ha' : a ∈ Aᶜ) (hb' : b ∈ Aᶜ) (hab : G.Adj a b) :
      G.Adj u b ∨ G.Adj v a := by
    simpa only [G.adj_comm a v] using
      hp u a v b (ha _ hu _ ha') (ha _ hv _ hb') (hn hu hb') (hn hv ha').symm huv hab
  have ban {a b z : Fin n} (ha' : a ∈ Aᶜ) (hb' : b ∈ Aᶜ) (hz : z ∈ Aᶜ)
      (hab : G.Adj a b) (hua : G.Adj u a) (hbz : b ≠ z) (huz : ¬ G.Adj u z) :
      ¬ G.Adj a z := by
    intro haz
    have hva := (cross ha' hz haz).resolve_left huz
    have h := (three_neighbors hG hk hab hua.symm hva.symm
      (hn hu hb').symm (hn hv hb').symm huv.ne).2 z haz
    exact h.elim hbz.symm (fun h => h.elim (hn hu hz).symm (hn hv hz).symm)
  refine ⟨h3,?_⟩
  intro z hz hzx hzy t ht hzt
  have huz := hu' hz hzx hzy
  have hxz := ban hx hy hz hxy hux hzy.symm huz
  have hyz := ban hy hx hz hxy.symm huy hzx.symm huz
  have htx : t ≠ x := fun e => hxz (e ▸ hzt.symm)
  have hty : t ≠ y := fun e => hyz (e ▸ hzt.symm)
  have hut := hu' ht htx hty
  have hxt := ban hx hy ht hxy hux hty.symm hut
  have hvz := (cross hz ht hzt).resolve_left hut
  have hvt := (cross ht hz hzt.symm).resolve_left huz
  have hvx : ¬ G.Adj v x := by
    intro h
    have h' := (three_neighbors hG hk huv.symm hvz hvt
      (hn hu hz) (hn hu ht) hzt.ne).2 x h
    exact h'.elim hux.ne.symm (fun e => e.elim hzx.symm htx.symm)
  rcases lt_or_gt_of_ne (hi.ne hzx) with h | h
  · exact (hp z x v y h (ha _ hv _ hy) hzy (hn hv hx).symm hvz.symm hxy).elim
      (fun e => hyz e.symm) (fun e => hvx e.symm)
  exact (hp x z u t h (ha _ hu _ ht) htx.symm (hn hu hz).symm hux.symm hzt).elim
    hxt (fun e => huz e.symm)

end

section
variable {n : ℕ}

/-- On the high side remove the two endpoints x,y. All the remaining
vertices have degree three into the low side. Of the two low vertices
to be avoided, u has no neighbors left and v has at most two. -/
theorem hall_after_pair {G : SimpleGraph (Fin n)} (hG : IsRealization G (fun _ => 3))
    (D C : Finset (Fin n)) {u v : Fin n} (hu : u ∉ D) (huv : G.Adj u v)
    (hn : ∀ z ∈ D, ∀ t, G.Adj z t → t ∈ C ∨ t = v) :
    ∃ f : D → Fin n, Function.Injective f ∧ ∀ z, f z ∈ C ∧ G.Adj z (f z) := by
  classical
  let L := fun z : D => C.filter (G.Adj z)
  suffices ∀ S : Finset D, S.card ≤ (S.biUnion L).card by
    obtain ⟨f,hi,hf⟩ := (all_card_le_biUnion_card_iff_exists_injective L).mp this
    exact ⟨f,hi,fun z => mem_filter.mp (hf z)⟩
  intro S
  let U := S.image Subtype.val
  let T := S.biUnion L
  have hs : U.card = S.card := card_image_of_injective _ Subtype.val_injective
  have hU : U ⊆ D := by
    intro z hz
    obtain ⟨y,_,rfl⟩ := mem_image.mp hz
    exact y.property
  have deg (z : Fin n) : (G.neighborFinset z).card = 3 := by
    rw [← Set.ncard_coe_finset,G.coe_neighborFinset]
    exact hG z
  let a := fun t => (U.filter (fun z => G.Adj z t)).card
  have ha (t : Fin n) : U.filter (fun z => G.Adj z t) ⊆ G.neighborFinset t := by
    intro z hz
    exact (G.mem_neighborFinset _ _).mpr (mem_filter.mp hz).2.symm
  have ha' (t : Fin n) : a t ≤ 3 := (card_le_card (ha t)).trans_eq (deg t)
  have hv : a v ≤ 2 := by
    have st : U.filter (fun z => G.Adj z v) ⊂ G.neighborFinset v := by
      refine ⟨ha v,fun h => hu (hU (mem_filter.mp (h ?_)).1)⟩
      exact (G.mem_neighborFinset _ _).mpr huv.symm
    have := card_lt_card st
    rw [deg] at this
    exact Nat.le_of_lt_succ this
  have hc : ∑ t ∈ insert v T, a t = S.card * 3 := by
    rw [← hs]
    have he : ∑ t ∈ insert v T, a t =
        ∑ z ∈ U, ((insert v T).filter (G.Adj z)).card := by
      simp only [a,Finset.card_filter]
      exact sum_comm
    rw [he]
    apply Finset.sum_const_nat
    intro z hz
    have hf : (insert v T).filter (G.Adj z) = G.neighborFinset z := by
      ext t
      rw [mem_filter,SimpleGraph.mem_neighborFinset]
      refine ⟨And.right,fun h => ⟨?_,h⟩⟩
      rcases hn z (hU hz) t h with h' | rfl
      · obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
        exact mem_insert_of_mem (mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨h',h⟩⟩)
      exact mem_insert_self _ _
    rw [hf,deg]
  have hl : ∑ t ∈ T, a t ≤ T.card * 3 := by
    simpa using (Finset.sum_le_sum (s := T) (fun t _ => ha' t))
  have he : ∑ t ∈ insert v T, a t ≤ a v + ∑ t ∈ T, a t := by
    by_cases hx : v ∈ T
    · rw [insert_eq_of_mem hx]; omega
    rw [sum_insert hx]
  change S.card ≤ T.card
  omega

end

section
variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- A matching covering and supported on the union of two given sets. -/
theorem cover_of_injection {D C : Finset (Fin n)} (hd : Disjoint D C)
    (hc : D.card = C.card) (f : D → Fin n) (hi : Function.Injective f)
    (hf : ∀ z, f z ∈ C ∧ G.Adj z (f z)) :
    ∃ M : SimpleGraph (Fin n), M ≤ G ∧
      (∀ z ∈ D ∪ C, ∃! t, M.Adj z t) ∧ (∀ z t, M.Adj z t → z ∈ D ∪ C) := by
  classical
  have he : univ.image f = C := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      exact (hf i).1
    rw [card_image_of_injective _ hi, card_univ, Fintype.card_coe, hc]
  let P := fun (z t : Fin n) => ∃ i : D, z = i.val ∧ t = f i
  have hle (z t : Fin n) (h : P z t) : G.Adj z t := by
    obtain ⟨i,rfl,rfl⟩ := h
    exact (hf i).2
  let M : SimpleGraph (Fin n) :=
    { Adj := fun z t => P z t ∨ P t z
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun z h => (hle z z (h.elim id id)).ne rfl⟩ }
  have hn (i j : D) : i.val ≠ f j := fun h =>
    Finset.disjoint_left.mp hd i.property (h.symm ▸ (hf j).1)
  refine ⟨M,fun z t h => h.elim (hle z t) (fun e => (hle t z e).symm),?_,?_⟩
  · intro z hz
    rcases mem_union.mp hz with h | h
    · let i : D := ⟨z,h⟩
      refine ⟨f i,Or.inl ⟨i,rfl,rfl⟩,?_⟩
      intro t ht
      rcases ht with ⟨j,hj,rfl⟩ | ⟨j,rfl,hj⟩
      · exact congrArg f (Subtype.ext hj.symm)
      exact (hn i j hj).elim
    rw [← he] at h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    refine ⟨i,Or.inr ⟨i,rfl,rfl⟩,?_⟩
    intro t ht
    rcases ht with ⟨j,hj,rfl⟩ | ⟨j,rfl,hj⟩
    · exact (hn j i hj.symm).elim
    exact congrArg Subtype.val (hi hj.symm)
  intro z t h
  rcases h with ⟨i,rfl,rfl⟩ | ⟨i,rfl,rfl⟩
  · exact mem_union_left _ i.property
  exact mem_union_right _ (hf i).1

theorem cover_add {S : Finset (Fin n)} {u v : Fin n} (hu : u ∉ S) (hv : v ∉ S)
    (h : G.Adj u v) (M : SimpleGraph (Fin n)) (hle : M ≤ G)
    (hc : ∀ z ∈ S, ∃! t, M.Adj z t) (hs : ∀ z t, M.Adj z t → z ∈ S) :
    ∃ N : SimpleGraph (Fin n), N ≤ G ∧
      (∀ z ∈ insert u (insert v S), ∃! t, N.Adj z t) ∧
      (∀ z t, N.Adj z t → z ∈ insert u (insert v S)) ∧ N.Adj u v := by
  have hn := h.ne
  let P := fun z t => z = u ∧ t = v ∨ z = v ∧ t = u ∨ M.Adj z t
  have he (z t : Fin n) (h' : P z t) : G.Adj z t := by
    rcases h' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | e
    · exact h
    · exact h.symm
    exact hle e
  let N : SimpleGraph (Fin n) :=
    { Adj := P
      symm := ⟨fun z t h' => by
        rcases h' with a | b | c
        · exact Or.inr (Or.inl a.symm)
        · exact Or.inl b.symm
        exact Or.inr (Or.inr c.symm)⟩
      loopless := ⟨fun z hz => (he z z hz).ne rfl⟩ }
  refine ⟨N,fun z t => he z t,?_,?_,Or.inl ⟨rfl,rfl⟩⟩
  · intro z hz
    simp only [mem_insert] at hz
    rcases hz with rfl | rfl | hz
    · refine ⟨v,Or.inl ⟨rfl,rfl⟩,?_⟩
      rintro t (a|b|e)
      · exact a.2
      · exact (hn b.1).elim
      exact (hu (hs _ _ e)).elim
    · refine ⟨u,Or.inr (Or.inl ⟨rfl,rfl⟩),?_⟩
      rintro t (a|b|e)
      · exact (hn a.1.symm).elim
      · exact b.2
      exact (hv (hs _ _ e)).elim
    obtain ⟨t,ht,ht'⟩ := hc _ hz
    refine ⟨t,Or.inr (Or.inr ht),?_⟩
    rintro w (a|b|e)
    · exact (hu (a.1 ▸ hz)).elim
    · exact (hv (b.1 ▸ hz)).elim
    exact ht' _ e
  intro z t h'
  simp only [mem_insert]
  exact h'.imp And.left (fun hh => hh.imp And.left (hs _ _))

end

section
variable {n k : ℕ}

/-- Color a cubic obstruction to bipartiteness by removing one factor
through the only internal edge on the high side. -/
theorem hub_factors {G : SimpleGraph (Fin n)} (hG : IsRealization G (fun _ => 3))
    {A : Finset (Fin n)} (hc : A.card = Aᶜ.card)
    {u v x y : Fin n} (hu : u ∈ A) (hv : v ∈ A) (hx : x ∈ Aᶜ) (hy : y ∈ Aᶜ)
    (huv : G.Adj u v) (hxy : G.Adj x y) (hux : G.Adj u x) (huy : G.Adj u y)
    (hh : ∀ z ∈ Aᶜ, z ≠ x → z ≠ y → ∀ t ∈ Aᶜ, ¬ G.Adj z t) :
    HasDisjointOneFactors G 3 := by
  classical
  have hn {a b : Fin n} (ha : a ∈ A) (hb : b ∈ Aᶜ) : a ≠ b :=
    fun e => mem_compl.mp hb (e ▸ ha)
  have hs := (three_neighbors hG le_rfl huv hux huy (hn hv hx) (hn hv hy) hxy.ne).2
  let D := ((Aᶜ).erase x).erase y
  let C := (A.erase u).erase v
  have hD (z : Fin n) : z ∈ D ↔ z ≠ y ∧ z ≠ x ∧ z ∈ Aᶜ := by simp [D]
  have hC (z : Fin n) : z ∈ C ↔ z ≠ v ∧ z ≠ u ∧ z ∈ A := by simp [C]
  have hd : Disjoint D C := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    exact mem_compl.mp ((hD z).mp hz).2.2 ((hC z).mp hz').2.2
  have hdc : D.card = C.card := by
    have h₁ : y ∈ (Aᶜ).erase x := mem_erase.mpr ⟨hxy.ne.symm,hy⟩
    have h₂ : v ∈ A.erase u := mem_erase.mpr ⟨huv.ne.symm,hv⟩
    dsimp only [D,C]
    rw [card_erase_of_mem h₁,card_erase_of_mem h₂,card_erase_of_mem hx,card_erase_of_mem hu,hc]
  have hnot : u ∉ D := fun h => mem_compl.mp ((hD _).mp h).2.2 hu
  have he (z : Fin n) (hz : z ∈ D) (t : Fin n) (h : G.Adj z t) : t ∈ C ∨ t = v := by
    obtain ⟨hzy,hzx,hz⟩ := (hD z).mp hz
    have ht : t ∈ A := by
      by_contra ht
      exact hh _ hz hzx hzy _ (mem_compl.mpr ht) h
    have htu : t ≠ u := by
      rintro rfl
      exact (hs _ h.symm).elim (hn hv hz).symm (fun e => e.elim hzx hzy)
    by_cases htv : t = v
    · exact Or.inr htv
    exact Or.inl ((hC _).mpr ⟨htv,htu,ht⟩)
  obtain ⟨f,hi,hf⟩ := hall_after_pair hG D C hnot huv he
  obtain ⟨M,hM,hcM,hsM⟩ := cover_of_injection hd hdc f hi hf
  have hu' : u ∉ D ∪ C := by simp [hnot,hC]
  have hv' : v ∉ D ∪ C := by simp [hD,hC,hv]
  obtain ⟨L,hL,hcL,hsL,_⟩ := cover_add hu' hv' huv M hM hcM hsM
  have hx' : x ∉ insert u (insert v (D ∪ C)) := by
    simp [hD,hC,(hn hu hx).symm,(hn hv hx).symm,mem_compl.mp hx]
  have hy' : y ∉ insert u (insert v (D ∪ C)) := by
    simp [hD,hC,(hn hu hy).symm,(hn hv hy).symm,mem_compl.mp hy]
  obtain ⟨P,hP,hcP,_,hpx⟩ := cover_add hx' hy' hxy L hL hcL hsL
  have hp (z : Fin n) : ∃! t, P.Adj z t := by
    apply hcP
    simp only [mem_insert,mem_union,hC,hD,mem_compl]
    tauto
  have hreg : IsRealization (G \ P) (fun _ => 2) := by
    intro z
    have h := Set.ncard_sdiff_add_ncard_of_subset
      (show P.neighborSet z ⊆ G.neighborSet z from fun _ h => hP h)
    obtain ⟨t,ht,ht'⟩ := hp z
    have hw : (P.neighborSet z).ncard = 1 := by
      apply Set.ncard_eq_one.mpr
      refine ⟨t,?_⟩
      ext w
      exact ⟨ht' _,fun he => by rw [Set.mem_singleton_iff.mp he]; exact ht⟩
    rw [hw,hG] at h
    rw [SimpleGraph.neighborSet_sdiff]
    exact Nat.add_right_cancel h
  have hno : ¬ ∃ z ∈ Aᶜ, ∃ t ∈ Aᶜ, (G \ P).Adj z t := by
    rintro ⟨z,hz,t,ht,h⟩
    have hz' : z = x ∨ z = y := by
      by_contra! he
      exact hh _ hz he.1 he.2 _ ht h.1
    have ht' : t = x ∨ t = y := by
      by_contra! he
      exact hh _ ht he.1 he.2 _ hz h.1.symm
    have ne := h.ne
    rcases hz' with rfl | rfl <;> rcases ht' with rfl | rfl
    · exact ne rfl
    · exact h.2 hpx
    · exact h.2 hpx.symm
    exact ne rfl
  have hno' := mt (both_halves _ hreg A hc).mp hno
  apply prepend_factor ⟨hP,hp⟩
  apply bip_factors _ hreg
  refine ⟨SimpleGraph.Coloring.mk (fun z => if z ∈ A then 0 else 1) ?_⟩
  intro i j h
  by_cases hi : i ∈ A <;> by_cases hj : j ∈ A
  · exact (hno' ⟨_,hi,_,hj,h⟩).elim
  · simp [hi,hj]
  · simp [hi,hj]
  exact (hno ⟨_,mem_compl.mpr hi,_,mem_compl.mpr hj,h⟩).elim

end

theorem cubic_side {n k : ℕ} {G : SimpleGraph (Fin n)} (hG : IsRealization G (fun _ => k))
    (hk : k ≤ 3) {w : Fin n → ℤ} (hi : Function.Injective w)
    (hp : ∀ i j p q, w i < w j → w p < w q → i ≠ q → j ≠ p →
      G.Adj i p → G.Adj j q → G.Adj i q ∨ G.Adj j p)
    {A : Finset (Fin n)} (hc : A.card = Aᶜ.card) (ha : ∀ i ∈ A, ∀ j ∈ Aᶜ, w i < w j)
    {u v x y : Fin n} (hu : u ∈ A) (hv : v ∈ A) (hx : x ∈ Aᶜ) (hy : y ∈ Aᶜ)
    (huv : G.Adj u v) (hxy : G.Adj x y) (hux : G.Adj u x) (huy : G.Adj u y) :
    HasDisjointOneFactors G k := by
  obtain ⟨rfl,hh⟩ := high_unique hG hk hi hp ha hu hv hx hy huv hxy hux huy
  exact hub_factors hG hc hu hv hx hy huv hxy hux huy hh

/-- Unconditional factorization up through degree three. -/
theorem small_factors {n k : ℕ} (he : Even n) (hk : k ≤ 3)
    (G : SimpleGraph (Fin n)) (e : Equiv.Perm (Fin n))
    (hG : IsRealization G (fun _ => k))
    (hp : ∀ u v x y, e u < e v → e x < e y → u ≠ y → v ≠ x →
      G.Adj u x → G.Adj v y → G.Adj u y ∨ G.Adj v x) :
    HasDisjointOneFactors G k := by
  classical
  by_cases h : G.Colorable 2
  · exact bip_factors _ hG h
  obtain ⟨A,hc,ha,⟨u,hu,v,hv,huv⟩,⟨x,hx,y,hy,hxy⟩⟩ := cut_edges he G hG e h
  let w := fun z => ((e z).val : ℤ)
  have hi : Function.Injective w := fun _ _ h => e.injective (Fin.ext (Int.ofNat_injective h))
  have hp' : ∀ i j p q, w i < w j → w p < w q → i ≠ q → j ≠ p →
      G.Adj i p → G.Adj j q → G.Adj i q ∨ G.Adj j p :=
    fun i j p q h₁ h₂ => hp i j p q (Int.ofNat_lt.mp h₁) (Int.ofNat_lt.mp h₂)
  have ha' : ∀ i ∈ A, ∀ j ∈ Aᶜ, w i < w j := fun _ hi _ hj => Int.ofNat_lt.mpr (ha _ hi _ hj)
  let t := fun z => -w z
  have ht : Function.Injective t := fun _ _ h => hi (neg_injective h)
  have hr : ∀ i j p q, t i < t j → t p < t q → i ≠ q → j ≠ p →
      G.Adj i p → G.Adj j q → G.Adj i q ∨ G.Adj j p :=
    fun i j p q hij hpq hiq hjp hip hjq =>
      (hp' j i q p (neg_lt_neg_iff.mp hij) (neg_lt_neg_iff.mp hpq) hjp hiq hjq hip).symm
  have hr' : ∀ i ∈ Aᶜ, ∀ j ∈ (Aᶜ)ᶜ, t i < t j := by
    rw [compl_compl]
    exact fun _ hi _ hj => neg_lt_neg (ha' _ hj _ hi)
  have hc' : Aᶜ.card = (Aᶜ)ᶜ.card := by rw [compl_compl,hc]
  have hu' : u ∈ (Aᶜ)ᶜ := by rwa [compl_compl]
  have hv' : v ∈ (Aᶜ)ᶜ := by rwa [compl_compl]
  have hn {a b : Fin n} (ha : a ∈ A) (hb : b ∈ Aᶜ) : a ≠ b :=
    fun e => mem_compl.mp hb (e ▸ ha)
  have h₁ := hp u x v y (ha _ hu _ hx) (ha _ hv _ hy) (hn hu hy) (hn hv hx).symm huv hxy
  have h₂ := hp u y v x (ha _ hu _ hy) (ha _ hv _ hx) (hn hu hx) (hn hv hy).symm huv hxy.symm
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exact cubic_side hG hk hi hp' hc ha' hu hv hx hy huv hxy h₂ h₁
  · exact cubic_side hG hk ht hr hc' hr' hy hx hu' hv' hxy.symm huv h₁.symm h₂
  · exact cubic_side hG hk ht hr hc' hr' hx hy hu' hv' hxy huv h₂.symm h₁
  exact cubic_side hG hk hi hp' hc ha' hv hu hx hy huv.symm hxy h₁.symm h₂.symm

/-- The original equivalence for every degree list and k at most three. -/
theorem through_three {n : ℕ} (he : Even n) (d : Fin n → ℕ) (hg : IsGraphic d)
    {k : ℕ} (hk : k ≤ 3) :
    (∃ G, IsRealization G d ∧ HasDisjointOneFactors G k) ↔
      ((∀ i, k ≤ d i) ∧ IsGraphic fun i => d i - k) :=
  pack_of_colors d hg k (fun _ => small_factors he hk)

/-- The sparse case of ordered regular graph factorization. -/
def H1 : Prop :=
  ∀ n : ℕ, Even n → ∀ k : ℕ, 4 ≤ k → 2 * k < n →
    ∀ (W : SimpleGraph (Fin n)) (e : Equiv.Perm (Fin n)),
      IsRealization W (fun _ => k) → ¬ W.Colorable 2 →
      (∀ u v x y, e u < e v → e x < e y → u ≠ y → v ≠ x →
        W.Adj u x → W.Adj v y → W.Adj u y ∨ W.Adj v x) →
      HasDisjointOneFactors W k

/-- The dense case of ordered regular graph factorization. -/
def H2 : Prop :=
  ∀ n : ℕ, Even n → ∀ k : ℕ, 4 ≤ k → n ≤ 2 * k →
    ∀ (W : SimpleGraph (Fin n)) (e : Equiv.Perm (Fin n)),
      IsRealization W (fun _ => k) → ¬ W.Colorable 2 →
      (∀ u v x y, e u < e v → e x < e y → u ≠ y → v ≠ x →
        W.Adj u x → W.Adj v y → W.Adj u y ∨ W.Adj v x) →
      HasDisjointOneFactors W k

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2204_04299.main := by
  intro h₁ h₂ n he d hg k
  by_cases hk : k ≤ 3
  · exact through_three he d hg hk
  apply pack_of_colors d hg k
  intro _ W e hw hp
  by_cases hb : W.Colorable 2
  · exact bip_factors W hw hb
  rcases lt_or_ge (2 * k) n with h | h
  · exact h₁ n he k (by omega) h W e hw hb hp
  exact h₂ n he k (by omega) h W e hw hb hp

end OMA.R_arxiv_2204_04299_R2
