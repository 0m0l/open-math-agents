import OMAReductions.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R4

/-!
# Counting returns on opposite corners of directed squares

Use the two-step cuts of arXiv:1204.4516, retaining the terms from
directed squares. For each ordered pair at distance two, count the
two-step paths back. The mean must exceed one in a strict cut core.
Thus squares with unique middle vertices in both directions do not
suffice, even when there are many such squares.

The remaining cases distinguish whether a single diagonal has multiple
middle vertices on both sides.
-/

namespace OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R4_H1_R1

open OMA.S_opg_non_edges_vs_feedback_edge_sets_in_digraphs Finset
open scoped Classical

variable {V : Type}

private lemma oriented (G : Digraph V)
    (hs : ∀ (m : ℕ) (c : Fin m → V), m ≤ 3 → ¬ IsDirectedCycle G c) :
    (∀ a b, G.Adj a b → ¬ G.Adj b a) ∧
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) := by
  have ne (a b : V) (h : G.Adj a b) : a ≠ b := by
    rintro rfl
    exact hs 1 (fun _ => a) (by decide)
      ⟨by decide, fun i j _ => Subsingleton.elim i j, fun _ => h⟩
  constructor
  · intro a b h k
    apply hs 2 ![a,b] (by decide)
    refine ⟨by decide, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [ne _ _ h, ne _ _ k]
    · intro i
      fin_cases i
      · exact h
      · exact k
  · intro a b c h k l
    apply hs 3 ![a,b,c] (by decide)
    refine ⟨by decide, ?_, ?_⟩
    · intro i j
      have hab := ne _ _ h
      have hbc := ne _ _ k
      have hca := ne _ _ l
      fin_cases i <;> fin_cases j <;>
        simp [hab, hbc, hca, Ne.symm hab, Ne.symm hbc, Ne.symm hca]
    · intro i
      fin_cases i
      · exact h
      · exact k
      · exact l

/-- Every exit gives two charges. The first lands at the head of
the exit, the second at its tail unless the exit closes a square.
Pairs at distance two also give unused missing pairs at their targets. -/
private lemma charge [DecidableEq V] (S : Finset V) (R : V → V → Prop)
    (asym : ∀ a b, R a b → ¬ R b a)
    (tri : ∀ a b c, R a b → R b c → ¬ R c a) :
    let B (r : V → V → Prop) (v : V) :=
      S.filter fun x => r v x ∨ ∃ w ∈ S, r v w ∧ r w x
    let D := (S ×ˢ S).filter fun p => p.2 ∈ B R p.1 ∧ ¬ R p.1 p.2
    let E := (D ×ˢ S).filter fun p => R p.1.2 p.2 ∧ R p.2 p.1.1
    let A := S.sigma fun v => (B R v ×ˢ (S \ B R v)).filter fun p => R p.1 p.2
    let M := S.sigma fun v => (B (flip R) v ×ˢ (S \ B (flip R) v)).filter
      fun p => p.1 ≠ p.2 ∧ ¬ R p.1 p.2 ∧ ¬ R p.2 p.1
    2 * A.card + D.card ≤ M.card + E.card := by
  intro B D E A M
  have outside (v : V) : v ∉ B (flip R) v := by
    intro h
    rcases (mem_filter.mp h).2 with h | ⟨w, _, h, k⟩
    · exact asym _ _ h h
    · exact asym _ _ h k
  have diag (v x : V) (h : (v,x) ∈ D) :
      v ∈ B (flip R) x ∧ v ≠ x ∧ ¬ R v x ∧ ¬ R x v := by
    obtain ⟨hs, hx, hn⟩ := mem_filter.mp h
    obtain ⟨w, hw, k, l⟩ := (mem_filter.mp hx).2.resolve_left hn
    have hv : v ∈ B (flip R) x :=
      mem_filter.mpr ⟨(mem_product.mp hs).1, Or.inr ⟨w, hw, l, k⟩⟩
    exact ⟨hv, fun e => outside x (e ▸ hv), hn, tri _ _ _ k l⟩
  have exit (v x y : V) (h : ⟨v,(x,y)⟩ ∈ A) :
      (v,x) ∈ D ∧ R x y ∧ y ∈ S ∧ y ∉ B R v := by
    obtain ⟨hv, hxy⟩ := mem_sigma.mp h
    obtain ⟨hp, e⟩ := mem_filter.mp hxy
    obtain ⟨hx, hy⟩ := mem_product.mp hp
    obtain ⟨hys, ho⟩ := mem_sdiff.mp hy
    refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hv,(mem_filter.mp hx).1⟩, hx, ?_⟩, e, hys, ho⟩
    exact fun k => ho (mem_filter.mpr ⟨hys, Or.inr ⟨x,(mem_filter.mp hx).1,k,e⟩⟩)
  let first := M.filter fun t => R t.2.1 t.1
  let rest := M.filter fun t => ¬ R t.2.1 t.1
  let closes : (Σ _ : V, V × V) → Prop := fun t => R t.2.2 t.1
  have one : A.card ≤ first.card := by
    apply card_le_card_of_injOn (fun t => ⟨t.2.2,(t.2.1,t.1)⟩)
    · rintro ⟨v,x,y⟩ h
      obtain ⟨hd, e, hy, ho⟩ := exit v x y h
      obtain ⟨hv, hx⟩ := mem_product.mp (mem_filter.mp hd).1
      obtain ⟨_, ne, na, nb⟩ := diag v x hd
      refine mem_filter.mpr ⟨mem_sigma.mpr ⟨hy, mem_filter.mpr
        ⟨mem_product.mpr ⟨mem_filter.mpr ⟨hx, Or.inl e⟩, mem_sdiff.mpr ⟨hv, ?_⟩⟩,
          ne.symm, nb, na⟩⟩, e⟩
      intro bad
      apply ho
      refine mem_filter.mpr ⟨hy, ?_⟩
      rcases (mem_filter.mp bad).2 with k | ⟨w,hw,k,l⟩
      · exact Or.inl k
      · exact Or.inr ⟨w,hw,l,k⟩
    · rintro ⟨v,x,y⟩ _ ⟨a,b,c⟩ _ h
      simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      rfl
  have two : (A.filter fun t => ¬ closes t).card ≤
      (rest.filter fun t => t.2.2 ≠ t.1).card := by
    apply card_le_card_of_injOn (fun t => ⟨t.2.1,(t.1,t.2.2)⟩)
    · rintro ⟨v,x,y⟩ h
      obtain ⟨ha, nc⟩ := mem_filter.mp h
      obtain ⟨hd,e,hy,ho⟩ := exit v x y ha
      obtain ⟨_,hx⟩ := mem_product.mp (mem_filter.mp hd).1
      obtain ⟨hv, _, na, nb⟩ := diag v x hd
      have ne : y ≠ x := by rintro rfl; exact asym _ _ e e
      have out : y ∉ B (flip R) x := by
        intro bad
        rcases (mem_filter.mp bad).2 with k | ⟨w,_,k,l⟩
        · exact asym _ _ e k
        · exact tri _ _ _ e l k
      have nv : v ≠ y := by rintro rfl; exact nb e
      have ny : ¬ R v y := fun k => ho (mem_filter.mpr ⟨hy, Or.inl k⟩)
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sigma.mpr ⟨hx, mem_filter.mpr
        ⟨mem_product.mpr ⟨hv, mem_sdiff.mpr ⟨hy,out⟩⟩, nv, ny, nc⟩⟩, na⟩, ne⟩
    · rintro ⟨v,x,y⟩ _ ⟨a,b,c⟩ _ h
      simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      rfl
  have three : D.card ≤ (rest.filter fun t => ¬ t.2.2 ≠ t.1).card := by
    apply card_le_card_of_injOn (fun p => ⟨p.2,(p.1,p.2)⟩)
    · rintro ⟨v,x⟩ hd
      obtain ⟨_,hx⟩ := mem_product.mp (mem_filter.mp hd).1
      obtain ⟨hv,ne,na,nb⟩ := diag v x hd
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sigma.mpr ⟨hx, mem_filter.mpr
        ⟨mem_product.mpr ⟨hv, mem_sdiff.mpr ⟨hx,outside x⟩⟩, ne, na, nb⟩⟩, na⟩, not_not.mpr rfl⟩
    · exact fun _ _ _ _ h => congrArg Sigma.snd h
  have four : (A.filter closes).card ≤ E.card := by
    apply card_le_card_of_injOn (fun t => ((t.1,t.2.1),t.2.2))
    · rintro ⟨v,x,y⟩ h
      obtain ⟨ha, hc⟩ := mem_filter.mp h
      obtain ⟨hd, e, hy, _⟩ := exit v x y ha
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hd,hy⟩,e,hc⟩
    · rintro ⟨v,x,y⟩ _ ⟨a,b,c⟩ _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨⟨rfl,rfl⟩,rfl⟩ := h
      rfl
  have hm : first.card + rest.card = M.card :=
    card_filter_add_card_filter_not (s := M) (fun t => R t.2.1 t.1)
  have hr := card_filter_add_card_filter_not (s := rest) (fun t => t.2.2 ≠ t.1)
  have ha := card_filter_add_card_filter_not (s := A) closes
  omega

private lemma strict [DecidableEq V] (S : Finset V) (R : V → V → Prop)
    (asym : ∀ a b, R a b → ¬ R b a)
    (arc : ∃ u ∈ S, ∃ v ∈ S, R u v)
    (cut : ∀ A : Finset V, A.Nonempty → A ⊂ S →
      ((A ×ˢ (S \ A)).filter (fun p => p.1 ≠ p.2 ∧ ¬ R p.1 p.2 ∧ ¬ R p.2 p.1)).card <
      2 * ((A ×ˢ (S \ A)).filter (fun p => R p.1 p.2)).card) :
    let B (v : V) := S.filter fun x => R v x ∨ ∃ w ∈ S, R v w ∧ R w x
    let A := S.sigma fun v => (B v ×ˢ (S \ B v)).filter fun p => R p.1 p.2
    let M := S.sigma fun v => (B v ×ˢ (S \ B v)).filter
      fun p => p.1 ≠ p.2 ∧ ¬ R p.2 p.1 ∧ ¬ R p.1 p.2
    M.card < 2 * A.card := by
  intro B A M
  unfold M A
  rw [card_sigma, card_sigma, mul_sum]
  have bound (v : V) (hv : v ∈ S) (hb : (B v).Nonempty) :
      ((B v ×ˢ (S \ B v)).filter (fun p => p.1 ≠ p.2 ∧ ¬ R p.2 p.1 ∧ ¬ R p.1 p.2)).card <
      2 * ((B v ×ˢ (S \ B v)).filter (fun p => R p.1 p.2)).card := by
    have hsub : B v ⊂ S := by
      refine ⟨filter_subset _ _, fun h => ?_⟩
      rcases (mem_filter.mp (h hv)).2 with k | ⟨w,_,k,l⟩
      · exact asym _ _ k k
      · exact asym _ _ k l
    have h := cut _ hb hsub
    refine lt_of_eq_of_lt ?_ h
    congr 1
    ext p
    simp only [mem_filter]
    tauto
  apply sum_lt_sum
  · intro v hv
    by_cases hb : (B v).Nonempty
    · exact (bound v hv hb).le
    · simp [not_nonempty_iff_eq_empty.mp hb]
  · obtain ⟨u,hu,v,hv,e⟩ := arc
    exact ⟨u,hu,bound u hu ⟨v,mem_filter.mpr ⟨hv,Or.inl e⟩⟩⟩

private lemma excess [DecidableEq V] (S : Finset V) (R : V → V → Prop)
    (asym : ∀ a b, R a b → ¬ R b a)
    (tri : ∀ a b c, R a b → R b c → ¬ R c a)
    (arc : ∃ u ∈ S, ∃ v ∈ S, R u v)
    (cut : ∀ A : Finset V, A.Nonempty → A ⊂ S →
      ((A ×ˢ (S \ A)).filter (fun p => p.1 ≠ p.2 ∧ ¬ R p.1 p.2 ∧ ¬ R p.2 p.1)).card <
      2 * min ((A ×ˢ (S \ A)).filter (fun p => R p.1 p.2)).card
        (((S \ A) ×ˢ A).filter (fun p => R p.1 p.2)).card) :
    let B (v : V) := S.filter fun x => R v x ∨ ∃ w ∈ S, R v w ∧ R w x
    let D := (S ×ˢ S).filter fun p => p.2 ∈ B p.1 ∧ ¬ R p.1 p.2
    D.card < ((D ×ˢ S).filter fun p => R p.1.2 p.2 ∧ R p.2 p.1.1).card := by
  let B (r : V → V → Prop) (v : V) :=
    S.filter fun x => r v x ∨ ∃ w ∈ S, r v w ∧ r w x
  let D (r : V → V → Prop) := (S ×ˢ S).filter fun p => p.2 ∈ B r p.1 ∧ ¬ r p.1 p.2
  let E (r : V → V → Prop) := (D r ×ˢ S).filter fun p => r p.1.2 p.2 ∧ r p.2 p.1.1
  let A (r : V → V → Prop) :=
    S.sigma fun v => (B r v ×ˢ (S \ B r v)).filter fun p => r p.1 p.2
  let M (r : V → V → Prop) := S.sigma fun v => (B r v ×ˢ (S \ B r v)).filter
      fun p => p.1 ≠ p.2 ∧ ¬ r p.2 p.1 ∧ ¬ r p.1 p.2
  have ar : ∀ a b, flip R a b → ¬ flip R b a := fun a b => asym b a
  have tr : ∀ a b c, flip R a b → flip R b c → ¬ flip R c a :=
    fun a b c h k => tri c b a k h
  have fwd : 2 * (A R).card + (D R).card ≤ (M (flip R)).card + (E R).card :=
    charge S R asym tri
  have rev : 2 * (A (flip R)).card + (D (flip R)).card ≤ (M R).card + (E (flip R)).card :=
    charge S (flip R) ar tr
  have sf : (M R).card < 2 * (A R).card := strict S R asym arc fun T ht hs =>
    lt_of_lt_of_le (cut T ht hs) (Nat.mul_le_mul_left _ (min_le_left _ _))
  have sr : (M (flip R)).card < 2 * (A (flip R)).card := by
    apply strict S (flip R) ar
    · obtain ⟨u,hu,v,hv,e⟩ := arc
      exact ⟨v,hv,u,hu,e⟩
    intro T ht hs
    have h := lt_of_lt_of_le (cut T ht hs) (Nat.mul_le_mul_left _ (min_le_right _ _))
    refine lt_of_le_of_lt ?_ (lt_of_lt_of_le h (Nat.mul_le_mul_left 2 ?_))
    · apply card_le_card
      intro p hp
      obtain ⟨hp,ne,a,b⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨hp,ne,b,a⟩
    · apply card_le_card_of_injOn Prod.swap
      · rintro ⟨a,b⟩ h
        obtain ⟨hp,e⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨mem_product.mpr (mem_product.mp hp).symm,e⟩
      · exact Prod.swap_injective.injOn
  have swap (r : V → V → Prop) (p : V × V) (h : p ∈ D r) : p.swap ∈ D (flip r) := by
    obtain ⟨hp,hb,hn⟩ := mem_filter.mp h
    obtain ⟨w,hw,k,l⟩ := (mem_filter.mp hb).2.resolve_left hn
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hb,ha⟩,
      mem_filter.mpr ⟨ha, Or.inr ⟨w,hw,l,k⟩⟩,hn⟩
  have d : (D R).card ≤ (D (flip R)).card :=
    card_le_card_of_injOn Prod.swap (swap R) Prod.swap_injective.injOn
  have e : (E (flip R)).card ≤ (E R).card := by
    apply card_le_card_of_injOn (fun t => (t.1.swap,t.2))
    · intro t ht
      obtain ⟨hp,k,l⟩ := mem_filter.mp ht
      obtain ⟨hd,hy⟩ := mem_product.mp hp
      exact mem_filter.mpr ⟨mem_product.mpr ⟨swap (flip R) _ hd, hy⟩,l,k⟩
    · rintro ⟨⟨a,b⟩,x⟩ _ ⟨⟨c,d⟩,y⟩ _ h
      simp only [Prod.swap_prod_mk, Prod.mk.injEq] at h
      obtain ⟨⟨rfl,rfl⟩,rfl⟩ := h
      rfl
  change (D R).card < (E R).card
  omega

/-- No diagonal has two different middle vertices in each direction. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
    (∀ (m : ℕ) (c : Fin m → V), m ≤ 3 → ¬ IsDirectedCycle G c) →
    ∀ S : Finset V,
      (∀ A : Finset V, A.Nonempty → A ⊂ S →
        ((A ×ˢ (S \ A)).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)).card <
          2 * min
            ((A ×ˢ (S \ A)).filter (fun p => G.Adj p.1 p.2)).card
            (((S \ A) ×ˢ A).filter (fun p => G.Adj p.1 p.2)).card) →
      (∀ a ∈ S, ∀ b ∈ S, G.Adj a b → ∃ c ∈ S,
        (G.Adj a c ∨ G.Adj c a) ∧ (G.Adj b c ∨ G.Adj c b)) →
      (let B (v : V) := S.filter fun x => G.Adj v x ∨ ∃ w ∈ S, G.Adj v w ∧ G.Adj w x
       let D := (S ×ˢ S).filter fun p => p.2 ∈ B p.1 ∧ ¬ G.Adj p.1 p.2
       D.card < ((D ×ˢ S).filter fun p => G.Adj p.1.2 p.2 ∧ G.Adj p.2 p.1.1).card) →
      ¬ (∃ a ∈ S, ∃ b ∈ S,
        2 ≤ (S.filter fun w => G.Adj a w ∧ G.Adj w b).card ∧
        2 ≤ (S.filter fun w => G.Adj b w ∧ G.Adj w a).card) →
      ∃ F : Finset (V × V),
        F ⊆ (S ×ˢ S).filter (fun p => G.Adj p.1 p.2) ∧
        (∀ (m : ℕ) (c : Fin m → V), (∀ i, c i ∈ S) →
          ¬ IsDirectedCycle (deleteArcs G F) c) ∧
        4 * F.card ≤
          ((S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)).card

/-- A diagonal with two choices of middle vertex in each direction. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
    (∀ (m : ℕ) (c : Fin m → V), m ≤ 3 → ¬ IsDirectedCycle G c) →
    ∀ S : Finset V,
      (∀ A : Finset V, A.Nonempty → A ⊂ S →
        ((A ×ˢ (S \ A)).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)).card <
          2 * min
            ((A ×ˢ (S \ A)).filter (fun p => G.Adj p.1 p.2)).card
            (((S \ A) ×ˢ A).filter (fun p => G.Adj p.1 p.2)).card) →
      (∀ a ∈ S, ∀ b ∈ S, G.Adj a b → ∃ c ∈ S,
        (G.Adj a c ∨ G.Adj c a) ∧ (G.Adj b c ∨ G.Adj c b)) →
      (let B (v : V) := S.filter fun x => G.Adj v x ∨ ∃ w ∈ S, G.Adj v w ∧ G.Adj w x
       let D := (S ×ˢ S).filter fun p => p.2 ∈ B p.1 ∧ ¬ G.Adj p.1 p.2
       D.card < ((D ×ˢ S).filter fun p => G.Adj p.1.2 p.2 ∧ G.Adj p.2 p.1.1).card) →
      (∃ a ∈ S, ∃ b ∈ S,
        2 ≤ (S.filter fun w => G.Adj a w ∧ G.Adj w b).card ∧
        2 ≤ (S.filter fun w => G.Adj b w ∧ G.Adj w a).card) →
      ∃ F : Finset (V × V),
        F ⊆ (S ×ˢ S).filter (fun p => G.Adj p.1 p.2) ∧
        (∀ (m : ℕ) (c : Fin m → V), (∀ i, c i ∈ S) →
          ¬ IsDirectedCycle (deleteArcs G F) c) ∧
        4 * F.card ≤
          ((S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ G.Adj p.2 p.1)).card

theorem main : H1 → H2 → OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R4.H1 := by
  intro thin thick V _ _ G dec hs S cut common square
  have eq : dec = fun a b => Classical.propDecidable (G.Adj a b) := Subsingleton.elim _ _
  subst dec
  obtain ⟨c,hc,_,_,step⟩ := square
  have arc : ∃ u ∈ S, ∃ v ∈ S, G.Adj u v :=
    ⟨c 0,hc 0,c (finRotate 4 0),hc _,step 0⟩
  obtain ⟨asym,tri⟩ := oriented G hs
  have h := excess S G.Adj asym tri arc cut
  by_cases multi : (∃ a ∈ S, ∃ b ∈ S,
        2 ≤ (S.filter fun w => G.Adj a w ∧ G.Adj w b).card ∧
        2 ≤ (S.filter fun w => G.Adj b w ∧ G.Adj w a).card)
  · exact thick V G hs S cut common h multi
  · exact thin V G hs S cut common h multi

end OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R4_H1_R1
