import OMAReductions.R_alspach_hamilton_decomposition_abelian_cayley_R1_H2_R1

/-!
# Generating subsets and subgroup concentration in even valency

For valency 2k with k at least ten, select inverse pairs, pairing
involutions among themselves. Whenever possible take a step outside
the current subgroup. Each such choice at least doubles its order.

If no k-5 pairs generate, the group has order at least 2^(k-4).
Otherwise a generating set of b pairs exists with
5 ≤ b ≤ min (k-5) (max 5 (floor (log₂ |A|))). If the other pairs
generate too, induction gives two decompositions that lift to the
original graph. In the remaining case a proper subgroup contains
all but at most 2b steps, forcing |A| ≥ 4(k-b)+2.

The induction also removes spanning pairs with connected complement
above the base valency, and solves the case of all pairs spanning.
-/

namespace OMA.R_alspach_hamilton_decomposition_abelian_cayley_R1_H2_R1_H3_R1

open OMA.S_alspach_hamilton_decomposition_abelian_cayley
open OMA.R_alspach_hamilton_decomposition_abelian_cayley_R1
open SimpleGraph Finset

variable {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]

private def Decomp (G : SimpleGraph A) (k : ℕ) : Prop :=
  ∃ (u : Fin k → A) (c : ∀ i, G.Walk (u i) (u i)),
    (∀ i, (c i).IsHamiltonianCycle) ∧
    (∀ i j, i ≠ j → ∀ e ∈ (c i).edges, e ∉ (c j).edges) ∧
    (∀ e ∈ G.edgeSet, ∃ i, e ∈ (c i).edges)

omit [Fintype A] [DecidableEq A] [AddCommGroup A] in
private lemma edges_up {G H : SimpleGraph A} (h : G ≤ H) {a b : A} (p : G.Walk a b) :
    (p.mapLe h).edges = p.edges := by
  induction p with
  | nil => rfl
  | cons _ _ ih => exact congrArg (List.cons _) ih

omit [AddCommGroup A] in
private lemma inside {G H : SimpleGraph A} {k : ℕ} (h : G ≤ H) (d : Decomp G k) :
    ∃ c : Fin k → (Σ a : A, H.Walk a a),
      (∀ i, (c i).2.IsHamiltonianCycle) ∧
      (∀ i j, i ≠ j → ∀ e ∈ (c i).2.edges, e ∉ (c j).2.edges) ∧
      (∀ e, e ∈ G.edgeSet ↔ ∃ i, e ∈ (c i).2.edges) := by
  obtain ⟨u,w,ham,sep,cov⟩ := d
  refine ⟨fun i => ⟨u i, (w i).mapLe h⟩, fun i => ?_, ?_, ?_⟩
  · obtain ⟨hc,hl⟩ := Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mp (ham i)
    exact Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr
      ⟨hc.mapLe h, (Walk.length_mapLe _ _).trans hl⟩
  · simp only [edges_up]
    exact sep
  · simp only [edges_up]
    exact fun e => ⟨cov e, fun ⟨i,hi⟩ => (w i).edges_subset_edgeSet hi⟩

omit [AddCommGroup A] in
private lemma join_decomp {G H K : SimpleGraph A} {m n : ℕ}
    (cover : ∀ e, e ∈ K.edgeSet ↔ e ∈ G.edgeSet ∨ e ∈ H.edgeSet)
    (sep : ∀ e ∈ G.edgeSet, e ∉ H.edgeSet)
    (d : Decomp G m) (d' : Decomp H n) : Decomp K (m+n) := by
  obtain ⟨c,hc,sc,ec⟩ := inside (H := K) (edgeSet_subset_edgeSet.mp
    (fun e he => (cover e).mpr (.inl he))) d
  obtain ⟨b,hb,sb,eb⟩ := inside (H := K) (edgeSet_subset_edgeSet.mp
    (fun e he => (cover e).mpr (.inr he))) d'
  let f : Fin m ⊕ Fin n → (Σ a : A, K.Walk a a) := Sum.elim c b
  let t : Fin m ⊕ Fin n ≃ Fin (m+n) := finSumFinEquiv
  refine ⟨fun i => (f (t.symm i)).1, fun i => (f (t.symm i)).2, ?_, ?_, ?_⟩
  all_goals dsimp only
  · intro i
    cases t.symm i with
    | inl a => exact hc a
    | inr a => exact hb a
  · intro i j h
    have hn := t.symm.injective.ne h
    generalize t.symm i = x, t.symm j = y at hn ⊢
    rcases x with a|a <;> rcases y with q|q
    · exact sc a q (fun eq => hn (congrArg Sum.inl eq))
    · exact fun e he he' => sep e ((ec e).mpr ⟨a,he⟩) ((eb e).mpr ⟨q,he'⟩)
    · exact fun e he he' => sep e ((ec e).mpr ⟨q,he'⟩) ((eb e).mpr ⟨a,he⟩)
    · exact sb a q (fun eq => hn (congrArg Sum.inr eq))
  · intro e he
    rcases (cover e).mp he with g|g
    · obtain ⟨i,hi⟩ := (ec e).mp g
      exact ⟨t (.inl i), by rw [t.symm_apply_apply]; exact hi⟩
    · obtain ⟨i,hi⟩ := (eb e).mp g
      exact ⟨t (.inr i), by rw [t.symm_apply_apply]; exact hi⟩

private def SymmSteps (S : Finset A) : Prop := ∀ x ∈ S, -x ∈ S

omit [Fintype A] in
private lemma rest {T S : Finset A} (hs : SymmSteps S) (ht : SymmSteps T) :
    SymmSteps (S \ T) := by
  intro x hx
  obtain ⟨h,g⟩ := mem_sdiff.mp hx
  exact mem_sdiff.mpr ⟨hs x h, fun e => g (by simpa using ht _ e)⟩

private lemma combine {T S : Finset A} {m n : ℕ} (h0 : 0 ∉ S) (hs : SymmSteps S)
    (ht : SymmSteps T) (sub : T ⊆ S) (d : Decomp (cayley T) m)
    (d' : Decomp (cayley (S \ T)) n) : Decomp (cayley S) (m+n) := by
  have ht0 : 0 ∉ T := fun h => h0 (sub h)
  have hr0 : 0 ∉ S \ T := fun h => h0 (mem_sdiff.mp h).1
  apply join_decomp _ _ d d'
  · rintro ⟨x,y⟩
    rw [mem_edgeSet, mem_edgeSet, mem_edgeSet, cayley_adj_iff h0 hs,
      cayley_adj_iff ht0 ht, cayley_adj_iff hr0 (rest hs ht), mem_sdiff]
    exact ⟨fun h => or_iff_not_imp_left.mpr (fun hn => ⟨h,hn⟩), fun h => h.elim (@sub _) And.left⟩
  · rintro ⟨x,y⟩
    rw [mem_edgeSet, mem_edgeSet, cayley_adj_iff ht0 ht,
      cayley_adj_iff hr0 (rest hs ht), mem_sdiff]
    exact fun h g => g.2 h

/- In an even symmetric set we can pair any prescribed step, including an involution. -/
omit [Fintype A] in
private lemma pair_through (R : Finset A) (hr : SymmSteps R) (he : Even R.card)
    (x : A) (hx : x ∈ R) : ∃ P ⊆ R, SymmSteps P ∧ P.card = 2 ∧ x ∈ P := by
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    by_cases h : ∃ y ∈ R, -y ≠ y
    · obtain ⟨y,hy,hne⟩ := h
      let Q : Finset A := {-y,y}
      have sub : Q ⊆ R := insert_subset (hr _ hy) (singleton_subset_iff.mpr hy)
      have sym : SymmSteps Q := by
        intro z hz
        simp only [Q, mem_insert, mem_singleton] at hz ⊢
        rcases hz with rfl|rfl <;> simp
      have size : Q.card = 2 := card_pair hne
      by_cases hx' : x ∈ Q
      · exact ⟨Q,sub,sym,size,hx'⟩
      have c := card_sdiff_of_subset sub
      have l := card_le_card sub
      obtain ⟨P,hP,hq⟩ := ih (R \ Q)
        (ssubset_iff_of_subset sdiff_subset |>.mpr ⟨y,hy,fun hyq => (mem_sdiff.mp hyq).2 (by simp [Q])⟩)
        (rest hr sym) (by rw [Nat.even_iff] at he ⊢; omega) (mem_sdiff.mpr ⟨hx,hx'⟩)
      exact ⟨P,hP.trans sdiff_subset,hq⟩
    · have fix (y) (hy : y ∈ R) : -y = y := Classical.byContradiction fun hn => h ⟨y,hy,hn⟩
      have pos := card_pos.mpr ⟨x,hx⟩
      rw [Nat.even_iff] at he
      obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (show 1 < R.card by omega)
      obtain ⟨y,hy,hne⟩ : ∃ y ∈ R, x ≠ y := by
        by_cases hxa : x = a
        · exact ⟨b,hb,hxa.symm ▸ hab⟩
        · exact ⟨a,ha,hxa⟩
      have sub : ({x,y} : Finset A) ⊆ R := insert_subset hx (singleton_subset_iff.mpr hy)
      exact ⟨{x,y}, sub, fun z hz => by rwa [fix z (sub hz)], card_pair hne, by simp⟩

private def spanSteps (S : Finset A) := AddSubgroup.closure (S : Set A)

omit [Fintype A] [DecidableEq A] in
private lemma generating (S : Finset A) : (cayley S).Connected ↔ spanSteps S = ⊤ := by
  constructor
  · intro h
    apply top_unique
    intro x _
    obtain ⟨w⟩ := h 0 x
    have go {a b : A} (p : (cayley S).Walk a b) (ha : a ∈ spanSteps S) :
        b ∈ spanSteps S := by
      induction p with
      | nil => exact ha
      | @cons a b z e p ih =>
        apply ih
        have hb : b - a ∈ spanSteps S := by
          unfold cayley at e
          rw [SimpleGraph.fromRel_adj] at e
          rcases e.2 with g|g
          · exact AddSubgroup.subset_closure g
          · rw [← neg_sub]
            exact (spanSteps S).neg_mem (AddSubgroup.subset_closure g)
        simpa using (spanSteps S).add_mem hb ha
    exact go w (spanSteps S).zero_mem
  · intro h
    refine { preconnected := fun a b => ?_, nonempty := ⟨0⟩ }
    have go (x : A) (hx : x ∈ AddSubgroup.closure (S : Set A)) :
        ∀ y, (cayley S).Reachable y (y+x) := by
      induction hx using AddSubgroup.closure_induction with
      | mem x hx =>
        intro y
        by_cases g : y = y+x
        · rw [← g]
        · apply Adj.reachable
          unfold cayley
          rw [SimpleGraph.fromRel_adj]
          exact ⟨g, Or.inl (by simpa using (show x ∈ S from hx) : y+x-y ∈ S)⟩
      | zero => simp
      | add x z _ _ ix iz =>
        intro y
        rw [← add_assoc]
        exact (ix y).trans (iz (y+x))
      | neg x _ ix =>
        intro y
        simpa using (ix (y + -x)).symm
    have hx : b-a ∈ spanSteps S := by rw [h]; trivial
    simpa using go (b-a) hx a

omit [DecidableEq A] in
private lemma double_size {H K : AddSubgroup A} (lt : H < K) :
    2 * Nat.card H ≤ Nat.card K := by
  classical
  have hlt : Nat.card H < Nat.card K := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_lt_of_injective_not_surjective (Set.inclusion (show (H : Set A) ⊆ K from lt.le))
      (Set.inclusion_injective _) (by
        intro sur
        apply lt.not_ge
        intro x hx
        obtain ⟨y,hy⟩ := sur ⟨x,hx⟩
        have hyx : y.val = x := congrArg Subtype.val hy
        rw [← hyx]
        exact y.property)
  obtain ⟨m,hm⟩ := AddSubgroup.card_dvd_of_le lt.le
  have ht : 2 ≤ m := by
    by_contra! g
    rw [hm] at hlt
    interval_cases m <;> simp only [mul_zero, mul_one] at hlt <;> omega
  rw [hm,mul_comm]
  exact Nat.mul_le_mul_left _ ht

/- Grow by pairs. Until the generated subgroup fills the group, its order
at least doubles at every step. After that, arbitrary pairs suffice. -/
private lemma grow {S : Finset A} {k : ℕ} (hs : SymmSteps S) (hc : S.card = 2*k)
    (hg : (cayley S).Connected) (b : ℕ) (hbk : b ≤ k) :
    ∃ T ⊆ S, SymmSteps T ∧ T.card = 2*b ∧
      (spanSteps T = ⊤ ∨ 2^b ≤ Nat.card (spanSteps T)) := by
  classical
  induction b with
  | zero => exact ⟨∅, empty_subset _, by simp [SymmSteps], by simp,
      Or.inr (by rw [pow_zero]; exact Nat.card_pos)⟩
  | succ b ih =>
    obtain ⟨T,sub,ht,ct,g⟩ := ih (by omega)
    have cr : (S \ T).card = 2*(k-b) := by rw [card_sdiff_of_subset sub]; omega
    obtain ⟨x,hx,good⟩ : ∃ x ∈ S \ T, spanSteps T ≠ ⊤ → x ∉ spanSteps T := by
      by_cases h : spanSteps T = ⊤
      · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (S \ T).card by omega)
        exact ⟨x,hx,fun e => (e h).elim⟩
      have bad : ¬ (S : Set A) ⊆ spanSteps T := by
        intro hh
        apply h
        apply top_unique
        rw [← (generating S).mp hg]
        exact (AddSubgroup.closure_le _).mpr hh
      obtain ⟨x,hx,hn⟩ := Set.not_subset.mp bad
      exact ⟨x,mem_sdiff.mpr ⟨hx,fun e => hn (AddSubgroup.subset_closure e)⟩,fun _ => hn⟩
    obtain ⟨P,hP,hp,cp,xp⟩ := pair_through _ (rest hs ht) (by rw [cr]; exact even_two_mul _) x hx
    have hd : Disjoint T P := disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp (hP hb)).2 ha
    refine ⟨T ∪ P,union_subset sub (hP.trans sdiff_subset), ?_, ?_, ?_⟩
    · intro a ha
      exact mem_union.mpr ((mem_union.mp ha).imp (ht a) (hp a))
    · rw [card_union_of_disjoint hd,ct,cp]; omega
    · have le : spanSteps T ≤ spanSteps (T ∪ P) :=
        AddSubgroup.closure_mono (show (T : Set A) ⊆ ↑(T ∪ P) from fun _ h => mem_union_left _ h)
      by_cases eq : spanSteps T = ⊤
      · exact Or.inl (top_unique (eq ▸ le))
      have lt : spanSteps T < spanSteps (T ∪ P) :=
        lt_of_le_not_ge le fun ge => good eq (ge (AddSubgroup.subset_closure (mem_union_right T xp)))
      right
      rw [pow_succ', Nat.mul_comm 2 (2^b)]
      have := double_size lt
      have := g.resolve_left eq
      omega

omit [DecidableEq A] in
private lemma half_order (H : AddSubgroup A) (h : H ≠ ⊤) :
    2 * Nat.card H ≤ Fintype.card A := by
  have hlt := double_size (lt_top_iff_ne_top.mpr h)
  rw [Nat.card_congr (AddSubgroup.topEquiv (G := A)).toEquiv, Nat.card_eq_fintype_card (α := A)] at hlt
  exact hlt

private lemma pairs_only (S : Finset A) (k : ℕ) (h0 : 0 ∉ S) (hs : SymmSteps S)
    (hc : S.card = 2*k)
    (all : ∀ P ⊆ S, SymmSteps P → P.card = 2 → (cayley P).Connected) :
    Decomp (cayley S) k := by
  induction k generalizing S with
  | zero =>
    have h : S = ∅ := card_eq_zero.mp (by omega)
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
    rintro ⟨x,y⟩ he
    simp [h,cayley,SimpleGraph.fromRel_adj] at he
  | succ k ih =>
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
    obtain ⟨P,sub,hp,cp,_⟩ := pair_through S hs (by rw [hc]; exact even_two_mul _) x hx
    rw [add_comm k 1]
    apply combine h0 hs hp sub
    · exact case_k_eq_one P (fun e => h0 (sub e)) hp cp (all P sub hp cp)
    · exact ih _ (fun e => h0 (mem_sdiff.mp e).1) (rest hs hp)
        (by rw [card_sdiff_of_subset sub]; omega)
        (fun Q hQ => all Q (hQ.trans sdiff_subset))

private lemma core {S : Finset A} {k : ℕ} (hs : SymmSteps S) (hc : S.card = 2*k)
    (hg : (cayley S).Connected) (hk : 10 ≤ k) :
    (2^(k-4) ≤ Fintype.card A ∧
      ∀ T ⊆ S, SymmSteps T → T.card = 2*(k-5) → ¬ (cayley T).Connected) ∨
    ∃ b, 5 ≤ b ∧ b ≤ k-5 ∧ b ≤ max 5 (Nat.log 2 (Fintype.card A)) ∧
      ∃ T ⊆ S, SymmSteps T ∧ T.card = 2*b ∧ (cayley T).Connected := by
  classical
  let b := min (k-5) (max 5 (Nat.log 2 (Fintype.card A)))
  have hb : 5 ≤ b := by unfold b; omega
  have hb' : b ≤ k-5 := min_le_left _ _
  have hl : b ≤ max 5 (Nat.log 2 (Fintype.card A)) := min_le_right _ _
  obtain ⟨T,sub,ht,ct,g⟩ := grow hs hc hg b (by omega)
  by_cases ex : ∃ U ⊆ S, SymmSteps U ∧ U.card = 2*b ∧ (cayley U).Connected
  · exact Or.inr ⟨b,hb,hb',hl,ex⟩
  have ne : spanSteps T ≠ ⊤ := fun eq => ex ⟨T,sub,ht,ct,(generating T).mpr eq⟩
  have hp : 2^(b+1) ≤ Fintype.card A := by
    rw [pow_succ']
    exact (Nat.mul_le_mul_left 2 (g.resolve_left ne)).trans (half_order _ ne)
  have := Nat.le_log_of_pow_le (by decide : 1 < 2) hp
  have eq : b = k-5 := by unfold b at *; omega
  left
  refine ⟨by rwa [show k-4 = b+1 by omega], ?_⟩
  exact fun U hU hu cu cg => ex ⟨U,hU,hu,by rw [eq]; exact cu,cg⟩

private lemma concentrated {S T : Finset A} (h0 : 0 ∉ S) (hc : ¬ (cayley (S \ T)).Connected) :
    ∃ H : AddSubgroup A, H ≠ ⊤ ∧ (∀ x ∈ S \ T, x ∈ H) ∧
      2 * ((S \ T).card + 1) ≤ Fintype.card A := by
  let H := spanSteps (S \ T)
  have ne : H ≠ ⊤ := fun h => hc ((generating _).mpr h)
  have mem : ∀ x ∈ S \ T, x ∈ H := fun _ h => AddSubgroup.subset_closure h
  refine ⟨H,ne,mem,?_⟩
  have sub : (↑(insert 0 (S \ T)) : Set A) ⊆ H := by
    intro x hx
    rcases mem_insert.mp hx with rfl|h
    · exact H.zero_mem
    · exact mem _ h
  have le := Nat.card_le_card_of_injective (Set.inclusion sub) (Set.inclusion_injective _)
  rw [Nat.card_coe_set_eq, Set.ncard_coe_finset, card_insert_of_notMem (fun h => h0 (mem_sdiff.mp h).1)] at le
  exact (Nat.mul_le_mul_left 2 le).trans (half_order H ne)

/-- Base valencies from ten to eighteen with a nonspanning pair. -/
def H1 : Prop :=
  ∀ (r : ℕ) (d : Fin r → ℕ) [∀ i, NeZero (d i)], (∀ i, IsPrimePow (d i)) →
    ∀ (S : Finset (∀ i : Fin r, ZMod (d i))) (k : ℕ),
      5 ≤ k → k ≤ 9 → 2*k+1 ≤ Fintype.card (∀ i : Fin r, ZMod (d i)) →
      0 ∉ S → (∀ x ∈ S, -x ∈ S) → S.card = 2*k → (cayley S).Connected →
      (∃ P ⊆ S, (∀ x ∈ P, -x ∈ P) ∧ P.card = 2 ∧ ¬ (cayley P).Connected) →
      (6 ≤ k → ∀ P ⊆ S, (∀ x ∈ P, -x ∈ P) → P.card = 2 → (cayley P).Connected →
        ¬ (cayley (S \ P)).Connected) →
      ∃ (u : Fin k → (∀ i : Fin r, ZMod (d i)))
        (c : ∀ i, (cayley S).Walk (u i) (u i)),
        (∀ i, (c i).IsHamiltonianCycle) ∧
        (∀ i j, i ≠ j → ∀ e ∈ (c i).edges, e ∉ (c j).edges) ∧
        (∀ e ∈ (cayley S).edgeSet, ∃ i, e ∈ (c i).edges)

/-- Even after reserving just five pairs, the remaining steps cannot
generate the group. Its order is at least exponential in k. -/
def H2 : Prop :=
  ∀ (r : ℕ) (d : Fin r → ℕ) [∀ i, NeZero (d i)], (∀ i, IsPrimePow (d i)) →
    ∀ (S : Finset (∀ i : Fin r, ZMod (d i))) (k : ℕ),
      10 ≤ k → 2*k+1 ≤ Fintype.card (∀ i : Fin r, ZMod (d i)) →
      0 ∉ S → (∀ x ∈ S, -x ∈ S) → S.card = 2*k → (cayley S).Connected →
      (∃ P ⊆ S, (∀ x ∈ P, -x ∈ P) ∧ P.card = 2 ∧ ¬ (cayley P).Connected) →
      (6 ≤ k → ∀ P ⊆ S, (∀ x ∈ P, -x ∈ P) → P.card = 2 → (cayley P).Connected →
        ¬ (cayley (S \ P)).Connected) →
      2^(k-4) ≤ Fintype.card (∀ i : Fin r, ZMod (d i)) →
      (∀ T ⊆ S, (∀ x ∈ T, -x ∈ T) → T.card = 2*(k-5) → ¬ (cayley T).Connected) →
      ∃ (u : Fin k → (∀ i : Fin r, ZMod (d i)))
        (c : ∀ i, (cayley S).Walk (u i) (u i)),
        (∀ i, (c i).IsHamiltonianCycle) ∧
        (∀ i j, i ≠ j → ∀ e ∈ (c i).edges, e ∉ (c j).edges) ∧
        (∀ e ∈ (cayley S).edgeSet, ∃ i, e ∈ (c i).edges)

/-- A generating part of logarithmic size leaves the remaining steps
inside a proper subgroup. Every eligible generating part has this obstruction. -/
def H3 : Prop :=
  ∀ (r : ℕ) (d : Fin r → ℕ) [∀ i, NeZero (d i)], (∀ i, IsPrimePow (d i)) →
    ∀ (S : Finset (∀ i : Fin r, ZMod (d i))) (k : ℕ),
      10 ≤ k → 2*k+1 ≤ Fintype.card (∀ i : Fin r, ZMod (d i)) →
      0 ∉ S → (∀ x ∈ S, -x ∈ S) → S.card = 2*k → (cayley S).Connected →
      (∃ P ⊆ S, (∀ x ∈ P, -x ∈ P) ∧ P.card = 2 ∧ ¬ (cayley P).Connected) →
      (6 ≤ k → ∀ P ⊆ S, (∀ x ∈ P, -x ∈ P) → P.card = 2 → (cayley P).Connected →
        ¬ (cayley (S \ P)).Connected) →
      (∀ j, 5 ≤ j → j ≤ k-5 → ∀ U ⊆ S, (∀ x ∈ U, -x ∈ U) → U.card = 2*j →
        (cayley U).Connected → ¬ (cayley (S \ U)).Connected) →
      (∃ b, 5 ≤ b ∧ b ≤ k-5 ∧ b ≤ max 5 (Nat.log 2 (Fintype.card (∀ i : Fin r, ZMod (d i)))) ∧
        4*(k-b)+2 ≤ Fintype.card (∀ i : Fin r, ZMod (d i)) ∧
        ∃ T ⊆ S, (∀ x ∈ T, -x ∈ T) ∧ T.card = 2*b ∧ (cayley T).Connected ∧
          ∃ H : AddSubgroup (∀ i : Fin r, ZMod (d i)), H ≠ ⊤ ∧ ∀ x ∈ S \ T, x ∈ H) →
      ∃ (u : Fin k → (∀ i : Fin r, ZMod (d i)))
        (c : ∀ i, (cayley S).Walk (u i) (u i)),
        (∀ i, (c i).IsHamiltonianCycle) ∧
        (∀ i j, i ≠ j → ∀ e ∈ (c i).edges, e ∉ (c j).edges) ∧
        (∀ e ∈ (cayley S).edgeSet, ∃ i, e ∈ (c i).edges)

theorem main : H1 → H2 → H3 →
    OMA.R_alspach_hamilton_decomposition_abelian_cayley_R1_H2_R1.H3 := by
  classical
  intro low sparse trapped r d inst prime S k hk hn h0 hs hc hg
  change Decomp (cayley S) k
  change SymmSteps S at hs
  induction k using Nat.strong_induction_on generalizing S with
  | h k ih =>
    by_cases bad : ∃ P ⊆ S, SymmSteps P ∧ P.card = 2 ∧ ¬ (cayley P).Connected
    case neg =>
      exact pairs_only S k h0 hs hc fun P sub hp cp =>
        Classical.byContradiction fun h => bad ⟨P,sub,hp,cp,h⟩
    by_cases stuck : 6 ≤ k → ∀ P ⊆ S, SymmSteps P → P.card = 2 → (cayley P).Connected →
        ¬ (cayley (S \ P)).Connected
    case neg =>
      push Not at stuck
      obtain ⟨hk6,P,sub,hp,cp,conn,rem⟩ := stuck
      have small : Decomp (cayley P) 1 :=
        case_k_eq_one P (fun e => h0 (sub e)) hp cp conn
      have big : Decomp (cayley (S \ P)) (k-1) :=
        ih (k-1) (by omega) _ (by omega) (by omega) (fun e => h0 (mem_sdiff.mp e).1)
          (by rw [card_sdiff_of_subset sub]; omega) rem (rest hs hp)
      rw [show k = 1+(k-1) by omega]
      exact combine h0 hs hp sub small big
    by_cases hlow : k ≤ 9
    · exact low r d prime S k hk hlow hn h0 hs hc hg bad stuck
    have h10 : 10 ≤ k := by omega
    rcases core hs hc hg h10 with ⟨exp,none⟩ | ⟨b,hb,bk,bl,T,sub,ht,ct,conn⟩
    · exact sparse r d prime S k h10 hn h0 hs hc hg bad stuck exp none
    by_cases split : ∃ j, 5 ≤ j ∧ j ≤ k-5 ∧ ∃ U ⊆ S, SymmSteps U ∧ U.card = 2*j ∧
        (cayley U).Connected ∧ (cayley (S \ U)).Connected
    · obtain ⟨j,hj,jk,U,us,hu,cu,gu,gr⟩ := split
      have left : Decomp (cayley U) j :=
        ih j (by omega) _ hj (by omega) (fun e => h0 (us e)) cu gu hu
      have right : Decomp (cayley (S \ U)) (k-j) :=
        ih (k-j) (by omega) _ (by omega) (by omega) (fun e => h0 (mem_sdiff.mp e).1)
          (by rw [card_sdiff_of_subset us]; omega) gr (rest hs hu)
      rw [show k = j+(k-j) by omega]
      exact combine h0 hs hu us left right
    push Not at split
    obtain ⟨H,ne,mem,order⟩ := concentrated h0 (split b hb bk T sub ht ct conn)
    rw [card_sdiff_of_subset sub] at order
    exact trapped r d prime S k h10 hn h0 hs hc hg bad stuck split
      ⟨b,hb,bk,bl,by omega,T,sub,ht,ct,conn,H,ne,mem⟩

end OMA.R_alspach_hamilton_decomposition_abelian_cayley_R1_H2_R1_H3_R1
