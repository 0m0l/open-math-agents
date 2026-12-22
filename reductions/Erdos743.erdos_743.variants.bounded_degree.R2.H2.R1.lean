import OMAReductions.R_Erdos743_erdos_743_variants_bounded_degree_R2

namespace OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H2_R1

open Classical SimpleGraph

def H1 : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < n →
  ∀ (R : SimpleGraph (Fin n)) (I : Finset ℕ) (T : (k : ℕ) → SimpleGraph (Fin k)),
  I ⊆ Finset.Icc ((n+3)/4) (n/2) → n/20 ≤ I.card →
  ∑ k ∈ I, (k-1) = R.edgeFinset.card →
  let p := (R.edgeFinset.card : ℝ) / n.choose 2
  1/40 ≤ p → p ≤ 1/10 →
  (∀ v, |(R.degree v : ℝ)-p*n| ≤ δ*n) →
  (∀ u v, u ≠ v →
    |((Finset.univ.filter (fun w => R.Adj u w ∧ R.Adj v w)).card : ℝ)-p^2*n| ≤ δ*n) →
  (∀ k ∈ I, (T k).IsTree ∧ (T k).maxDegree ≤ d ∧
    n/210 ≤ (Finset.univ.filter (fun v => (T k).degree v = 1)).card) →
  ∃ (M : ℕ → Finset I) (O : ℕ → Finset (Fin n)) (C : I → Finset (Fin n)) (q L : ℕ),
  (0 < q ∧
  (∀ i < n, (M i).card = (O i).card) ∧
  (∀ i < n, ∀ k ∈ M i, 2*((O i ∩ C k).card+L+q) ≤ (M i).card) ∧
  (∀ i < n, ∀ z ∈ O i, 2*(((M i).filter fun k => z ∈ C k).card+L+q) ≤ (M i).card) ∧
  (∑ t : Fin n × (I ⊕ Fin n), ∏ i ∈ Finset.range n, (q +
    Sum.elim (fun k => if i < t.1.val ∧ k ∈ M i then (O i ∩ O t.1.val).card else 0)
      (fun z => if i < t.1.val ∧ z ∈ O i then (M i ∩ M t.1.val).card else 0) t.2))
    < 2^L*q^n) ∧
  (∀ i < n, n ≤ 10^11*(d+1)*(M i).card) ∧
  ∃ (u : ℕ → Fin n) (B : I → Set (Sym2 (Fin n))) (g : (k : I) → Fin k → (Fin n ⊕ ℕ)),
  let D := fun i => (fun z => s(u i,z)) '' (O i : Set (Fin n))
  (∀ k, B k ⊆ R.edgeSet) ∧ (∀ i < n, D i ⊆ R.edgeSet) ∧
  (∀ k l : I, (k : ℕ) < l → Disjoint (B k) (B l)) ∧
  (∀ i < n, ∀ k, Disjoint (B k) (D i)) ∧
  (∀ i j, i < j → j < n → Disjoint (D i) (D j)) ∧
  (∀ i < n, ∀ k ∈ M i, ∃ v, g k v = .inr i) ∧
  ∀ k : I, Function.Injective (g k) ∧
    (∀ v z, g k v = .inl z → z ∈ C k) ∧
    (∀ v i, g k v = .inr i → i < n ∧ k ∈ M i) ∧
    ∀ e, e ∈ ((T k).map (g k)).edgeSet ↔
      (∃ z ∈ B k, e = Sym2.map Sum.inl z) ∨
      ∃ i < n, k ∈ M i ∧ e = s(.inl (u i), .inr i)

def H2 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (K : Type) [Fintype K] [DecidableEq K] (M : ℕ → Finset K)
    (O : ℕ → Finset (Fin n)) (C : K → Finset (Fin n)) (q L : ℕ),
  (0 < q ∧
  (∀ i < n, (M i).card = (O i).card) ∧
  (∀ i < n, ∀ k ∈ M i, 2*((O i ∩ C k).card+L+q) ≤ (M i).card) ∧
  (∀ i < n, ∀ z ∈ O i, 2*(((M i).filter fun k => z ∈ C k).card+L+q) ≤ (M i).card) ∧
  (∑ t : Fin n × (K ⊕ Fin n), ∏ i ∈ Finset.range n, (q +
    Sum.elim (fun k => if i < t.1.val ∧ k ∈ M i then (O i ∩ O t.1.val).card else 0)
      (fun z => if i < t.1.val ∧ z ∈ O i then (M i ∩ M t.1.val).card else 0) t.2))
    < 2^L*q^n) →
  ∃ f : ℕ → K → Fin n, (∀ i < n, Set.InjOn (f i) (M i) ∧ (M i).image (f i) = O i ∧
    ∀ k ∈ M i, f i k ∉ C k) ∧
  ∀ k i j, i < j → j < n → k ∈ M i → k ∈ M j → f i k ≠ f j k

lemma edgeImage {X Y Z : Type} (T : SimpleGraph X) (g : X → Y) (f : Y → Z)
    (hg : Function.Injective g) (hi : Function.Injective (f ∘ g)) (e : Sym2 Z) :
    e ∈ (T.map (f ∘ g)).edgeSet ↔ ∃ a ∈ (T.map g).edgeSet, Sym2.map f a = e := by
  have h1 := SimpleGraph.edgeSet_map (⟨g,hg⟩ : X ↪ Y) T
  have h2 := SimpleGraph.edgeSet_map (⟨f ∘ g,hi⟩ : X ↪ Z) T
  change (T.map g).edgeSet = (Sym2.map g) '' T.edgeSet at h1
  change (T.map (f ∘ g)).edgeSet = (Sym2.map (f ∘ g)) '' T.edgeSet at h2
  rw [h1,h2,Sym2.map_comp]
  change _ ↔ e ∈ (Sym2.map f) '' ((Sym2.map g) '' T.edgeSet)
  rw [Set.image_image]
  rfl

lemma centreEq {n : ℕ} {c x y : Fin n} (he : s(c,x) = s(c,y)) : x = y := by
  rcases Sym2.eq_iff.mp he with ⟨_,h⟩|⟨h1,h2⟩
  · exact h
  · exact h2.trans h1

lemma tagInjection {n k : ℕ} (g : Fin k → Fin n ⊕ ℕ)
    (C : Finset (Fin n)) (a : ℕ → Fin n) (P : ℕ → Prop)
    (hg : Function.Injective g)
    (hc : ∀ v z, g v = .inl z → z ∈ C)
    (hp : ∀ v i, g v = .inr i → i < n ∧ P i)
    (ha : ∀ i < n, P i → a i ∉ C)
    (hd : ∀ i j, i < j → j < n → P i → P j → a i ≠ a j) :
    Function.Injective (Sum.elim id a ∘ g) := by
  intro v w he
  apply hg
  simp only [Function.comp_apply] at he
  cases hv : g v with
  | inl x =>
    cases hw : g w with
    | inl y =>
      rw [hv,hw] at he
      exact congrArg Sum.inl (show x = y from he)
    | inr i =>
      rw [hv,hw] at he
      change x = a i at he
      exact (ha i (hp w i hw).1 (hp w i hw).2 (he ▸ hc v x hv)).elim
  | inr i =>
    obtain ⟨hi,hpi⟩ := hp v i hv
    cases hw : g w with
    | inl y =>
      rw [hv,hw] at he
      change a i = y at he
      exact (ha i hi hpi (he.symm ▸ hc w y hw)).elim
    | inr j =>
      obtain ⟨hj,hpj⟩ := hp w j hw
      rw [hv,hw] at he
      change a i = a j at he
      rcases Nat.lt_trichotomy i j with hij|hij|hij
      · exact (hd i j hij hj hpi hpj he).elim
      · rw [hij]
      · exact (hd j i hij hi hpj hpi he.symm).elim

theorem main : H1 → H2 → OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2.H2 := by
  intro h1 h2 d hd
  obtain ⟨δ,hδ,N,hN⟩ := h1 d hd
  refine ⟨δ,hδ,N+1,?_⟩
  intro n hn R I T hs hsize he _heven p hlo hhi hr hc ht
  have hpos : 0 < n := by omega
  obtain ⟨M,O,C,q,L,hrules,_hsize,u,B,g,hB,hD,hBB,hBD,hDD,_htags,hg⟩ :=
    hN n (by omega) hpos R I T hs hsize he hlo hhi hr hc ht
  obtain ⟨a,ha,hdiff⟩ := h2 n hpos I M O C q L hrules
  let D := fun i => (fun z => s(u i,z)) '' (O i : Set (Fin n))
  let φ := fun k : I => Sum.elim id (fun i => a i k)
  let f := fun k : I => φ k ∘ g k
  have hinj : ∀ k, Function.Injective (f k) := by
    intro k
    exact tagInjection (g k) (C k) (fun i => a i k) (fun i => k ∈ M i)
      (hg k).1 (hg k).2.1 (hg k).2.2.1 (fun i hi => (ha i hi).2.2 k) (hdiff k)
  have hchosen : ∀ i < n, ∀ k ∈ M i, s(u i,a i k) ∈ D i := by
    intro i hi k hk
    refine ⟨a i k,?_,rfl⟩
    change a i k ∈ O i
    rw [← (ha i hi).2.1]
    exact Finset.mem_image_of_mem _ hk
  have hmap : ∀ (k : I) e, e ∈ ((T k).map (f k)).edgeSet →
      e ∈ B k ∨ ∃ i < n, k ∈ M i ∧ e ∈ D i ∧ e = s(u i,a i k) := by
    intro k e hk
    rw [show f k = φ k ∘ g k from rfl,edgeImage (T k) (g k) (φ k) (hg k).1 (hinj k)] at hk
    obtain ⟨w,hw,rfl⟩ := hk
    rcases ((hg k).2.2.2 w).mp hw with ⟨z,hz,rfl⟩|⟨i,hi,hm,rfl⟩
    · have hid : Sym2.map (φ k) (Sym2.map Sum.inl z) = z := by induction z; rfl
      exact .inl (hid.symm ▸ hz)
    · exact .inr ⟨i,hi,hm,hchosen i hi k hm,rfl⟩
  refine ⟨f,hinj,?_,?_⟩
  · intro k
    apply edgeSet_subset_edgeSet.mp
    intro e hk
    rcases hmap k e hk with h|⟨i,hi,_,h,_⟩
    · exact hB k h
    · exact hD i hi h
  · intro k l hkl
    apply Set.disjoint_left.mpr
    intro e hk hl
    rcases hmap k e hk with h|⟨i,hi,hm,he',hki⟩ <;>
      rcases hmap l e hl with h'|⟨j,hj,hm',he'',hlj⟩
    · exact Set.disjoint_left.mp (hBB k l hkl) h h'
    · exact Set.disjoint_left.mp (hBD j hj k) h he''
    · exact Set.disjoint_left.mp (hBD i hi l) h' he'
    · rcases Nat.lt_trichotomy i j with hij|hij|hij
      · exact Set.disjoint_left.mp (hDD i j hij hj) he' he''
      · subst j
        have hEq := (ha i hi).1 hm hm' (centreEq (hki.symm.trans hlj))
        exact Nat.ne_of_lt hkl (congrArg Subtype.val hEq)
      · exact Set.disjoint_left.mp (hDD j i hij hi) he'' he'

end OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H2_R1
