import OMAReductions.R_Erdos743_erdos_743_variants_bounded_degree_R2

namespace OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H3_R2

open Classical SimpleGraph

def H1 : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∃ δ : ℝ, 0 < δ ∧ ∃ A N : ℕ, ∀ n ≥ N,
  ∀ (R : SimpleGraph (Fin n)) (I : Finset ℕ) (T : (k : ℕ) → SimpleGraph (Fin k)),
  I ⊆ Finset.Icc ((n+3)/4) (n/2) → n/20 ≤ I.card →
  ∑ k ∈ I, (k-1) = R.edgeFinset.card →
  (∀ v, Even (R.degree v)) →
  let p := (R.edgeFinset.card : ℝ) / n.choose 2
  1/40 ≤ p → p ≤ 1/10 →
  (∀ v, |(R.degree v : ℝ)-p*n| ≤ δ*n) →
  (∀ u v, u ≠ v →
    |((Finset.univ.filter (fun w => R.Adj u w ∧ R.Adj v w)).card : ℝ)-p^2*n| ≤ δ*n) →
  (∀ k ∈ I, (T k).IsTree ∧ (T k).maxDegree ≤ d ∧
    (Finset.univ.filter (fun v => (T k).degree v = 1)).card < k/52 ∧
    ∃ h : Fin (n/100) × Fin 12 → Fin k, Function.Injective h ∧
      (∀ i (j : Fin 11), (T k).Adj (h (i,j.castSucc)) (h (i,j.succ))) ∧
      ∀ i j, (T k).degree (h (i,j)) = 2) →
  ∃ (g q L t : ℕ) (B : ℕ → Finset ℕ) (D : ℕ → ℕ → ℕ → ℕ → Prop)
    (p : ℕ → Fin t → ℕ) (E : ℕ → ℕ → Fin t → Prop)
    (m : (k : I) → Fin k → Fin g) (u : (k : I) → Fin k → ℕ → Fin n),
  let ok := fun (S : Finset ℕ) (f : ℕ → ℕ) =>
    ∀ i ∈ S, f i ∈ B i ∧ ∀ j ∈ S, j < i → D j (f j) i (f i)
  0 < q ∧ 0 < t ∧ t ≤ 200000*n^2 ∧ n ≤ g ∧ g ≤ 100000*n ∧ n ≤ A*q ∧ n ≤ A*L ∧
  t*2^(L/2) < 2^L ∧
  (∀ z, 2*(∑ i ∈ Finset.range g, p i z) ≤ (L/2)*q) ∧
  (∀ i < g, ∀ f, ok (Finset.range i) f →
    (∀ z, ((Finset.range i).filter fun j => E j (f j) z).card < L) →
    ∃ x : Fin q → ℕ, (∀ a, x a ∈ B i ∧ ∀ j < i, D j (f j) i (x a)) ∧
      (∀ z, (Finset.univ.filter fun a => E i (x a) z).card ≤ p i z) ∧
      n ≤ A*(Finset.univ.filter fun k : I => ∃ v, (m k v).val = i ∧
         Function.Injective (fun a => u k v (x a))).card) ∧
  ∀ S : Finset ℕ, S.card ≤ 4 → ∀ f, ok S f →
    let U := fun k : I => (T k).induce {v | (m k v).val ∈ S}
    let F := fun (k : I) (v : {v | (m k v).val ∈ S}) => u k v (f (m k v).val)
    (∀ k, Function.Injective (F k) ∧ (U k).map (F k) ≤ R) ∧
    ∀ k l : I, (k : ℕ) < l →
      Disjoint ((U k).map (F k)).edgeSet ((U l).map (F l)).edgeSet

def H2 : Prop :=
  ∀ (g q L t : ℕ) (B : ℕ → Finset ℕ) (D : ℕ → ℕ → ℕ → ℕ → Prop)
    (p : ℕ → Fin t → ℕ) (E : ℕ → ℕ → Fin t → Prop),
  let ok := fun (S : Finset ℕ) (f : ℕ → ℕ) =>
    ∀ i ∈ S, f i ∈ B i ∧ ∀ j ∈ S, j < i → D j (f j) i (f i)
  0 < q →
  t*2^(L/2) < 2^L →
  (∀ z, 2*(∑ i ∈ Finset.range g, p i z) ≤ (L/2)*q) →
  (∀ i < g, ∀ f, ok (Finset.range i) f →
    (∀ z, ((Finset.range i).filter fun j => E j (f j) z).card < L) →
    ∃ x : Fin q → ℕ, (∀ a, x a ∈ B i ∧ ∀ j < i, D j (f j) i (x a)) ∧
      (∀ z, (Finset.univ.filter fun a => E i (x a) z).card ≤ p i z)) →
  ∃ f, ok (Finset.range g) f

lemma restrictionAdj {X Y : Type} (T : SimpleGraph X) (F : X → Y) (V : Set X)
    (h : Function.Injective (fun v : V => F v))
    {x y : X} {p q : Y} (hx : x ∈ V) (hy : y ∈ V)
    (ha : T.Adj x y) (hp : F x = p) (hq : F y = q) :
    ((T.induce V).map (fun v : V => F v)).Adj p q := by
  exact (SimpleGraph.map_adj (⟨fun v : V => F v,h⟩ : V ↪ Y) _ p q).mpr
    ⟨⟨x,hx⟩,⟨y,hy⟩,ha,hp,hq⟩

lemma fourTags {g : ℕ} (a b c d : Fin g) :
    ({a.val,b.val,c.val,d.val} : Finset ℕ) ⊆ Finset.range g ∧
      ({a.val,b.val,c.val,d.val} : Finset ℕ).card ≤ 4 := by
  constructor
  · intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    exact Finset.mem_range.mpr (by rcases hi with rfl|rfl|rfl|rfl <;> exact Fin.isLt _)
  · have h := Finset.card_insert_le a.val {b.val,c.val,d.val}
    have h' := Finset.card_insert_le b.val {c.val,d.val}
    have h'' := Finset.card_insert_le c.val {d.val}
    rw [Finset.card_singleton] at h''
    omega

lemma glue {n g : ℕ} (R : SimpleGraph (Fin n)) (I : Finset ℕ)
    (T : (k : ℕ) → SimpleGraph (Fin k))
    (m : (k : I) → Fin k → Fin g) (F : (k : I) → Fin k → Fin n)
    (hs : ∀ S ⊆ Finset.range g, S.card ≤ 4 →
      let U := fun k : I => (T k).induce {v | (m k v).val ∈ S}
      let H := fun (k : I) (v : {v | (m k v).val ∈ S}) => F k v
      (∀ k, Function.Injective (H k) ∧ (U k).map (H k) ≤ R) ∧
      ∀ k l : I, (k : ℕ) < l →
        Disjoint ((U k).map (H k)).edgeSet ((U l).map (H l)).edgeSet) :
    (∀ k : I, Function.Injective (F k)) ∧
    (∀ k : I, (T k).map (F k) ≤ R) ∧
    (∀ k l : I, (k : ℕ) < l →
      Disjoint ((T k).map (F k)).edgeSet ((T l).map (F l)).edgeSet) := by
  have hi : ∀ k, Function.Injective (F k) := by
    intro k x y he
    have ht := fourTags (m k x) (m k y) (m k x) (m k y)
    have h := (hs _ ht.1 ht.2).1 k
    exact congrArg Subtype.val (h.1 (a₁ := ⟨x,by simp⟩) (a₂ := ⟨y,by simp⟩) he)
  refine ⟨hi,?_,?_⟩
  · intro k p q hpq
    obtain ⟨x,y,ha,hx,hy⟩ :=
      (SimpleGraph.map_adj (⟨F k,hi k⟩ : Fin k ↪ Fin n) (T k) p q).mp hpq
    have ht := fourTags (m k x) (m k y) (m k x) (m k y)
    have h := (hs _ ht.1 ht.2).1 k
    exact h.2 (restrictionAdj (T k) (F k) _ h.1 (by simp) (by simp) ha hx hy)
  · intro k l hkl
    apply Set.disjoint_left.mpr
    intro e
    induction e using Sym2.inductionOn with
    | _ p q =>
      intro hk hl
      obtain ⟨x,y,ha,hx,hy⟩ :=
        (SimpleGraph.map_adj (⟨F k,hi k⟩ : Fin k ↪ Fin n) (T k) p q).mp
          ((SimpleGraph.mem_edgeSet _).mp hk)
      obtain ⟨v,w,hb,hv,hw⟩ :=
        (SimpleGraph.map_adj (⟨F l,hi l⟩ : Fin l ↪ Fin n) (T l) p q).mp
          ((SimpleGraph.mem_edgeSet _).mp hl)
      have ht := fourTags (m k x) (m k y) (m l v) (m l w)
      have h := hs _ ht.1 ht.2
      exact Set.disjoint_left.mp (h.2 k l hkl)
        ((SimpleGraph.mem_edgeSet _).mpr
          (restrictionAdj (T k) (F k) _ (h.1 k).1 (by simp) (by simp) ha hx hy))
        ((SimpleGraph.mem_edgeSet _).mpr
          (restrictionAdj (T l) (F l) _ (h.1 l).1 (by simp) (by simp) hb hv hw))

theorem main : H1 → H2 → OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2.H3 := by
  intro h1 h2 d hd
  obtain ⟨δ,hδ,A,N,hN⟩ := h1 d hd
  refine ⟨δ,hδ,N,?_⟩
  intro n hn R I T hs hsize he heven p hlo hhi hr hc ht
  obtain ⟨g,q,L,t,B,D,P,E,m,u,hq,_ht,_tt,_gl,_gu,_nq,_nL,htest,hsum,hstep,hsmall⟩ :=
    hN n hn R I T hs hsize he heven hlo hhi hr hc ht
  have hx := h2 g q L t B D P E hq htest hsum
  obtain ⟨f,hf⟩ := hx (by
    intro i hi a ha hcnt
    obtain ⟨x,hx',hc',_⟩ := hstep i hi a ha hcnt
    exact ⟨x,hx',hc'⟩)
  refine ⟨fun k v => u k v (f (m k v).val),glue R I T m _ ?_⟩
  intro S hS hcard
  apply hsmall S hcard f
  intro i hi
  exact ⟨(hf i (hS hi)).1,fun j hj => (hf i (hS hi)).2 j (hS hj)⟩

end OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H3_R2
