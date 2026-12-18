import OMAReductions.R_Erdos743_erdos_743_variants_bounded_degree_R2

namespace OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R1

open Classical SimpleGraph

def H1 : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ η : ℝ, 0 < η → η ≤ 1/1000 →
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < n →
  ∀ (G : SimpleGraph (Fin n)) (S : Finset ℕ) (T : (k : ℕ) → SimpleGraph (Fin k)),
  S ⊆ Finset.Icc 2 n → 7*n/8 ≤ S.card →
  (∀ k ∈ S, (T k).IsTree ∧ (T k).maxDegree ≤ d) →
  let p := ((n.choose 2 - ∑ k ∈ S, (k-1) : ℕ) : ℝ) / n.choose 2
  1/40 ≤ p → p ≤ 1/10 →
  (∀ v, |(G.degree v : ℝ) - (1-p+3/2*η)*n| ≤ η^2*n) →
  ∃ (u : ℕ → Fin n) (C : S → SimpleGraph (Fin n)) (D : SimpleGraph (Fin n)) (L : ℕ)
    (A W : ℕ → Finset (Fin n)) (h : ℕ → ℕ),
  let K := ⨆ k : S, C k
  (∀ v, ∃ i < n, u i = v) ∧ (∀ i < n, ∀ j < n, u i = u j → i = j) ∧
  (∀ i < n-1, u i ∈ A i ∧ u (i+1) ∈ A i) ∧
  K ≤ G ∧ D ≤ G ∧ Disjoint K.edgeSet D.edgeSet ∧
  (∀ v, ((G \ K).degree v : ℝ) ≤ 8*η*n) ∧
  (100*(d+3) ≤ L ∧ 1000*(d+3)*n ≤ L^2 ∧
  (∀ v, 40*((Finset.range (n-1)).filter fun i => v ∈ A i).card ≤ L) ∧
  ∀ i < n-1, (A i).card = 3 ∧ h i ≤ d ∧ Disjoint (A i) (W i) ∧
    L ≤ ((W i).filter fun w => ∀ v ∈ A i, D.Adj w v).card ∧
    ∀ v ∈ W i, L ≤ ((W i).filter (D.Adj v)).card) ∧
  let V := Fin n ⊕ ℕ × ℕ
  let B := fun i => insert (u i) (insert (u (i+1)) (W i))
  ∃ (o : ℕ → S) (g : (k : S) → Fin k → V),
  (∀ k, Function.Injective (g k)) ∧
  (∀ k v i j, g k v = .inr (i,j) → i < n-1 ∧ j < h i + 2 ∧ o i = k) ∧
  (∀ i < n-1, ∀ v w, g (o i) v = .inl w → w ∉ B i) ∧
  (∀ i j, i < j → j < n-1 → o i = o j → Disjoint (B i) (B j)) ∧
  (∀ k l : S, (k : ℕ) < (l : ℕ) →
   Disjoint (C k).edgeSet (C l).edgeSet) ∧
  ∀ (k : S) e, e ∈ ((T k).map (g k)).edgeSet ↔
   (∃ z ∈ (C k).edgeSet, e = Sym2.map Sum.inl z) ∨
   ∃ i < n-1, o i = k ∧ ((∃ j < h i+1, e = s(.inr (i,0), .inr (i,j+1))) ∨
    ∃ v ∈ A i, v ≠ u i ∧ v ≠ u (i+1) ∧ e = s(.inr (i,0), .inl v))

def H2 : Prop :=
  ∀ (n d : ℕ), 0 < n →
  ∀ (D : SimpleGraph (Fin n)) (L : ℕ)
    (A W : ℕ → Finset (Fin n)) (h : ℕ → ℕ),
  (100*(d+3) ≤ L ∧ 1000*(d+3)*n ≤ L^2 ∧
  (∀ v, 40*((Finset.range (n-1)).filter fun i => v ∈ A i).card ≤ L) ∧
  ∀ i < n-1, (A i).card = 3 ∧ h i ≤ d ∧ Disjoint (A i) (W i) ∧
    L ≤ ((W i).filter fun w => ∀ v ∈ A i, D.Adj w v).card ∧
    ∀ v ∈ W i, L ≤ ((W i).filter (D.Adj v)).card) →
  ∃ (c : ℕ → Fin n) (R : ℕ → Finset (Fin n)),
  (∀ i < n-1, c i ∈ W i ∧ R i ⊆ W i ∧ (R i).card = h i ∧
    ∀ v ∈ A i ∪ R i, D.Adj (c i) v) ∧
  ∀ i j, i < j → j < n-1 →
    Disjoint ((A i ∪ R i).image (fun v => s(c i, v))) ((A j ∪ R j).image (fun v => s(c j, v)))


lemma labelLeaves {n h : ℕ} (c : Fin n) (F : Finset (Fin n))
    (hf : F.card = h+1) (hc : c ∉ F) :
    ∃ z : ℕ → Fin n, z 0 = c ∧
      (∀ j < h+2, ∀ k < h+2, z j = z k → j = k) ∧
      ∀ v, (∃ j < h+1, z (j+1) = v) ↔ v ∈ F := by
  let g := (Finset.equivFinOfCardEq hf).symm
  let f := fun j => if hj : j < h+1 then (g ⟨j,hj⟩).val else c
  let z := fun j => Nat.casesOn (motive := fun _ => Fin n) j c f
  have he : ∀ j (hj : j < h+1), z (j+1) = (g ⟨j,hj⟩).val := by
    intro j hj
    change f j = _
    exact dif_pos hj
  refine ⟨z,rfl,?_,?_⟩
  · intro j hj k hk hEq
    cases j with
    | zero =>
      cases k with
      | zero => rfl
      | succ k =>
        change c = z (k+1) at hEq
        rw [he k (by omega)] at hEq
        exact (hc (hEq.symm ▸ (g ⟨k,by omega⟩).property)).elim
    | succ j =>
      cases k with
      | zero =>
        change z (j+1) = c at hEq
        rw [he j (by omega)] at hEq
        exact (hc (hEq ▸ (g ⟨j,by omega⟩).property)).elim
      | succ k =>
        rw [he j (by omega),he k (by omega)] at hEq
        have h := g.injective (Subtype.ext hEq)
        exact congrArg Nat.succ (congrArg Fin.val h)
  · intro v
    constructor
    · rintro ⟨j,hj,rfl⟩
      rw [he j hj]
      exact (g ⟨j,hj⟩).property
    · intro hv
      obtain ⟨j,hj⟩ := g.surjective ⟨v,hv⟩
      refine ⟨j,j.isLt,?_⟩
      rw [he j j.isLt]
      exact congrArg Subtype.val hj

lemma extendTags {n k : ℕ} {S : Finset ℕ} (o : ℕ → S) (a : S)
    (B : ℕ → Finset (Fin n)) (h : ℕ → ℕ) (z : ℕ → ℕ → Fin n)
    (g : Fin k → (Fin n ⊕ ℕ × ℕ)) (hg : Function.Injective g)
    (ho : ∀ v i j, g v = .inr (i,j) → i < n-1 ∧ j < h i + 2 ∧ o i = a)
    (hf : ∀ i < n-1, o i = a → ∀ v w, g v = .inl w → w ∉ B i)
    (hd : ∀ i j, i < j → j < n-1 → o i = o j → Disjoint (B i) (B j))
    (hz : ∀ i < n-1, ∀ j < h i+2, z i j ∈ B i)
    (hi : ∀ i < n-1, ∀ j < h i+2, ∀ l < h i+2, z i j = z i l → j = l) :
    Function.Injective (Sum.elim id (fun p => z p.1 p.2) ∘ g) := by
  intro v w he
  apply hg
  simp only [Function.comp_apply] at he
  cases hv : g v with
  | inl x =>
    cases hw : g w with
    | inl y =>
      rw [hv,hw] at he
      exact congrArg Sum.inl (show x = y from he)
    | inr p =>
      obtain ⟨i,j⟩ := p
      obtain ⟨h1,h2,h3⟩ := ho w i j hw
      rw [hv,hw] at he
      change x = z i j at he
      exact (hf i h1 h3 v x hv (he.symm ▸ hz i h1 j h2)).elim
  | inr p =>
    obtain ⟨i,j⟩ := p
    obtain ⟨h1,h2,h3⟩ := ho v i j hv
    cases hw : g w with
    | inl x =>
      rw [hv,hw] at he
      change z i j = x at he
      exact (hf i h1 h3 w x hw (he ▸ hz i h1 j h2)).elim
    | inr q =>
      obtain ⟨i',j'⟩ := q
      obtain ⟨h1',h2',h3'⟩ := ho w i' j' hw
      rw [hv,hw] at he
      change z i j = z i' j' at he
      rcases Nat.lt_trichotomy i i' with hl|hl|hl
      · exact (Finset.disjoint_left.mp (hd i i' hl h1' (h3.trans h3'.symm))
          (hz i h1 j h2) (he.symm ▸ hz i' h1' j' h2')).elim
      · subst i'
        rw [hi i h1 j h2 j' h2' he]
      · exact (Finset.disjoint_left.mp (hd i' i hl h1 (h3'.trans h3.symm))
          (hz i' h1' j' h2') (he ▸ hz i h1 j h2)).elim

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

lemma slotImage {n : ℕ} (A R : Finset (Fin n)) (x y c : Fin n) (b : Bool)
    (z : ℕ → ℕ → Fin n) (i h : ℕ) (hx : x ∈ A) (hy : y ∈ A)
    (hne : x ≠ y) (hrx : x ∉ R) (hry : y ∉ R) (hz : z i 0 = c)
    (hz' : ∀ v, (∃ j < h+1, z i (j+1) = v) ↔ v ∈ insert (if b then x else y) R)
    (e : Sym2 (Fin n)) :
    (∃ a : Sym2 (Fin n ⊕ ℕ × ℕ),
      ((∃ j < h+1, a = s(.inr (i,0), .inr (i,j+1))) ∨
        ∃ v ∈ A, v ≠ x ∧ v ≠ y ∧ a = s(.inr (i,0), .inl v)) ∧
      Sym2.map (Sum.elim id (fun p => z p.1 p.2)) a = e) ↔
    e ∈ (A ∪ R).image (fun v => s(c,v)) ∧ e ≠ s(c, if b then y else x) := by
  have hp : ∀ v, ((∃ j < h+1, z i (j+1) = v) ∨ v ∈ A ∧ v ≠ x ∧ v ≠ y) ↔
      (v ∈ A ∪ R ∧ v ≠ if b then y else x) := by
    intro v
    rw [hz' v]
    by_cases hvx : v = x
    · subst v; cases b <;> simp [hx,hne,hrx]
    by_cases hvy : v = y
    · subst v; cases b <;> simp [hy,hne.symm,hry]
    cases b <;> simp [hvx,hvy,or_comm]
  constructor
  · rintro ⟨a,ha,hmap⟩
    have h : ∃ v, (v ∈ A ∪ R ∧ v ≠ if b then y else x) ∧ s(c,v) = e := by
      rcases ha with ⟨j,hj,rfl⟩|⟨v,hv,hvx,hvy,rfl⟩
      · refine ⟨z i (j+1),(hp _).mp (.inl ⟨j,hj,rfl⟩),?_⟩
        change s(z i 0,z i (j+1)) = e at hmap
        rwa [hz] at hmap
      · refine ⟨v,(hp _).mp (.inr ⟨hv,hvx,hvy⟩),?_⟩
        change s(z i 0,v) = e at hmap
        rwa [hz] at hmap
    obtain ⟨v,⟨hv,hn⟩,rfl⟩ := h
    exact ⟨Finset.mem_image.mpr ⟨v,hv,rfl⟩, fun he => hn (centreEq he)⟩
  · rintro ⟨hmem,hout⟩
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hmem
    have hn : v ≠ if b then y else x := by
      intro he
      exact hout (congrArg (fun w => s(c,w)) he)
    rcases (hp v).mpr ⟨hv,hn⟩ with ⟨j,hj,hj'⟩|⟨hm,hx',hy'⟩
    · refine ⟨s(.inr (i,0),.inr (i,j+1)), .inl ⟨j,hj,rfl⟩,?_⟩
      change s(z i 0,z i (j+1)) = s(c,v)
      rw [hz,hj']
    · refine ⟨s(.inr (i,0),.inl v), .inr ⟨v,hm,hx',hy',rfl⟩,?_⟩
      change s(z i 0,v) = s(c,v)
      rw [hz]

lemma liftStatic {n : ℕ} {S : Finset ℕ} (T : (k : ℕ) → SimpleGraph (Fin k))
    (u : ℕ → Fin n) (C : S → SimpleGraph (Fin n)) (D : SimpleGraph (Fin n))
    (A W : ℕ → Finset (Fin n)) (h : ℕ → ℕ) (o : ℕ → S)
    (g : (k : S) → Fin k → (Fin n ⊕ ℕ × ℕ))
    (hui : ∀ i < n, ∀ j < n, u i = u j → i = j)
    (huA : ∀ i < n-1, u i ∈ A i ∧ u (i+1) ∈ A i)
    (hKD : Disjoint (⨆ k : S, C k).edgeSet D.edgeSet)
    (hAW : ∀ i < n-1, Disjoint (A i) (W i))
    (hg : ∀ k, Function.Injective (g k))
    (ho : ∀ k v i j, g k v = .inr (i,j) → i < n-1 ∧ j < h i + 2 ∧ o i = k)
    (havoid : ∀ i < n-1, ∀ v w, g (o i) v = .inl w →
      w ∉ insert (u i) (insert (u (i+1)) (W i)))
    (hblocks : ∀ i j, i < j → j < n-1 → o i = o j →
      Disjoint (insert (u i) (insert (u (i+1)) (W i))) (insert (u j) (insert (u (j+1)) (W j))))
    (hC : ∀ k l : S, (k : ℕ) < (l : ℕ) → Disjoint (C k).edgeSet (C l).edgeSet)
    (hshape : ∀ (k : S) e, e ∈ ((T k).map (g k)).edgeSet ↔
      (∃ z ∈ (C k).edgeSet, e = Sym2.map Sum.inl z) ∨
      ∃ i < n-1, o i = k ∧ ((∃ j < h i+1, e = s(.inr (i,0), .inr (i,j+1))) ∨
       ∃ v ∈ A i, v ≠ u i ∧ v ≠ u (i+1) ∧ e = s(.inr (i,0), .inl v)))
    (c : ℕ → Fin n) (R : ℕ → Finset (Fin n))
    (hstars : (∀ i < n-1, c i ∈ W i ∧ R i ⊆ W i ∧ (R i).card = h i ∧
      ∀ v ∈ A i ∪ R i, D.Adj (c i) v) ∧
      ∀ i j, i < j → j < n-1 →
       Disjoint ((A i ∪ R i).image (fun v => s(c i, v))) ((A j ∪ R j).image (fun v => s(c j, v))))
    (b : ℕ → Bool) :
    ∃ f : (k : S) → Fin k → Fin n,
    (∀ k, Function.Injective (f k)) ∧
    (∀ k l : S, (k : ℕ) < (l : ℕ) →
      Disjoint ((T k).map (f k)).edgeSet ((T l).map (f l)).edgeSet) ∧
    let P := ⨆ k : S, (T k).map (f k)
    ∀ e, e ∈ P.edgeSet ↔ e ∈ (⨆ k : S, C k).edgeSet ∨
      ∃ i < n-1, e ∈ (A i ∪ R i).image (fun v => s(c i, v)) ∧
        e ≠ s(c i, u (if b i then i+1 else i)) := by
  let B := fun i => insert (u i) (insert (u (i+1)) (W i))
  let pick := fun i => if b i then u i else u (i+1)
  let F := fun i => insert (pick i) (R i)
  have hpick : ∀ i < n-1, pick i ∈ A i := by
    intro i hi
    dsimp only [pick]; split
    · exact (huA i hi).1
    · exact (huA i hi).2
  have hAR : ∀ i < n-1, ∀ v ∈ A i, v ∉ R i :=
    fun i hi _ hv hr => Finset.disjoint_left.mp (hAW i hi) hv ((hstars.1 i hi).2.1 hr)
  have ez : ∀ i : ℕ, ∃ z : ℕ → Fin n, i < n-1 → z 0 = c i ∧
      (∀ j < h i+2, ∀ k < h i+2, z j = z k → j = k) ∧
      ∀ v, (∃ j < h i+1, z (j+1) = v) ↔ v ∈ F i := by
    intro i
    by_cases hi : i < n-1
    · have hf : (F i).card = h i + 1 := by
        rw [show F i = insert (pick i) (R i) from rfl,
          Finset.card_insert_of_notMem (hAR i hi _ (hpick i hi)), (hstars.1 i hi).2.2.1]
      have hc : c i ∉ F i := by
        intro hin
        have hc' : c i ∈ A i ∪ R i := by
          rcases Finset.mem_insert.mp hin with he|hv
          · exact Finset.mem_union_left _ (he.symm ▸ hpick i hi)
          · exact Finset.mem_union_right _ hv
        exact ((hstars.1 i hi).2.2.2 (c i) hc').ne rfl
      obtain ⟨z,hz⟩ := labelLeaves (c i) (F i) hf hc
      exact ⟨z, fun _ => hz⟩
    · exact ⟨fun _ => c i, fun h' => (hi h').elim⟩
  let z := fun i => Classical.choose (ez i)
  have hz := fun i hi => Classical.choose_spec (ez i) hi
  have hfit : ∀ i < n-1, ∀ j < h i + 2, z i j ∈ B i := by
    intro i hi j hj
    cases j with
    | zero =>
      rw [show z i 0 = c i from (hz i hi).1]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hstars.1 i hi).1)
    | succ j =>
      have hF : z i (j+1) ∈ F i := ((hz i hi).2.2 _).mp ⟨j,by omega,rfl⟩
      rcases Finset.mem_insert.mp hF with he|hr
      · rw [he]; dsimp only [pick]; split
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ((hstars.1 i hi).2.1 hr))
  let φ : (Fin n ⊕ ℕ × ℕ) → Fin n := Sum.elim id (fun p => z p.1 p.2)
  let f := fun k : S => φ ∘ g k
  have hi : ∀ k, Function.Injective (f k) := by
    intro k
    refine extendTags o k B h z (g k) (hg k) (ho k) ?_ hblocks hfit
      (fun i h' => (hz i h').2.1)
    intro i h' he
    subst k
    exact havoid i h'
  let L := fun i => (A i ∪ R i).image (fun v => s(c i, v))
  let M := fun i => s(c i, u (if b i then i+1 else i))
  have hid : ∀ a : Sym2 (Fin n), Sym2.map φ (Sym2.map Sum.inl a) = a := by
    intro a; induction a; rfl
  have heq : ∀ i < n-1, ∀ e,
      (∃ a : Sym2 (Fin n ⊕ ℕ × ℕ),
        ((∃ j < h i+1, a = s(.inr (i,0), .inr (i,j+1))) ∨
          ∃ v ∈ A i, v ≠ u i ∧ v ≠ u (i+1) ∧ a = s(.inr (i,0), .inl v)) ∧
        Sym2.map φ a = e) ↔ e ∈ L i ∧ e ≠ M i := by
    intro i hi' e
    have hne : u i ≠ u (i+1) := fun he => Nat.ne_of_lt (Nat.lt_succ_self i)
      (hui i (by omega) (i+1) (by omega) he)
    unfold M
    rw [apply_ite u]
    exact slotImage (A i) (R i) (u i) (u (i+1)) (c i) (b i) z i (h i)
      (huA i hi').1 (huA i hi').2 hne (hAR i hi' _ (huA i hi').1)
      (hAR i hi' _ (huA i hi').2) (hz i hi').1 (hz i hi').2.2 e
  have hedges : ∀ (k : S) e, e ∈ ((T k).map (f k)).edgeSet ↔
      e ∈ (C k).edgeSet ∨ ∃ i < n-1, o i = k ∧ e ∈ L i ∧ e ≠ M i := by
    intro k e
    rw [show f k = φ ∘ g k from rfl,edgeImage (T k) (g k) φ (hg k) (hi k)]
    constructor
    · rintro ⟨a,ha,rfl⟩
      rcases (hshape k a).mp ha with ⟨w,hw,rfl⟩|⟨i,hi',ho',ha'⟩
      · rw [hid]; exact .inl hw
      · exact .inr ⟨i,hi',ho',(heq i hi' _).mp ⟨a,ha',rfl⟩⟩
    · rintro (hc|⟨i,hi',ho',he⟩)
      · exact ⟨Sym2.map Sum.inl e,(hshape k _).mpr (.inl ⟨e,hc,rfl⟩),hid e⟩
      · obtain ⟨a,ha,he'⟩ := (heq i hi' _).mpr he
        exact ⟨a,(hshape k a).mpr (.inr ⟨i,hi',ho',ha⟩),he'⟩
  have hcl : ∀ (k : S) i, i < n-1 → ∀ e ∈ (C k).edgeSet, e ∉ L i := by
    intro k i hi' e hc he
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp he
    exact Set.disjoint_left.mp hKD (edgeSet_mono (le_iSup C k) hc) ((hstars.1 i hi').2.2.2 v hv)
  refine ⟨f,hi,?_,?_⟩
  · intro k l hkl
    apply Set.disjoint_left.mpr
    intro e hk hl
    rcases (hedges k e).mp hk with hc|⟨i,hi',hoi,he,_⟩ <;>
      rcases (hedges l e).mp hl with hc'|⟨j,hj',hoj,he',_⟩
    · exact Set.disjoint_left.mp (hC k l hkl) hc hc'
    · exact hcl k j hj' e hc he'
    · exact hcl l i hi' e hc' he
    · rcases Nat.lt_trichotomy i j with ht|ht|ht
      · exact Finset.disjoint_left.mp (hstars.2 i j ht hj') he he'
      · subst j
        exact (Nat.ne_of_lt hkl) (congrArg Subtype.val (hoi.symm.trans hoj))
      · exact Finset.disjoint_left.mp (hstars.2 j i ht hi') he' he
  · intro P e
    dsimp only [P]
    rw [edgeSet_iSup, edgeSet_iSup, Set.mem_iUnion, Set.mem_iUnion]
    constructor
    · rintro ⟨k,hk⟩
      rcases (hedges k e).mp hk with hc|⟨i,hi',_,he⟩
      · exact .inl ⟨k,hc⟩
      · exact .inr ⟨i,hi',he⟩
    · rintro (⟨k,hk⟩|⟨i,hi',he⟩)
      · exact ⟨k,(hedges k e).mpr (.inl hk)⟩
      · exact ⟨o i,(hedges (o i) e).mpr (.inr ⟨i,hi',rfl,he⟩)⟩

lemma incidencePlus {n : ℕ} (P : SimpleGraph (Fin n)) (e : Sym2 (Fin n))
    (hne : e ∉ P.edgeSet) (v : Fin n) :
    ∃ J : Finset (Sym2 (Fin n)),
      (∀ z, z ∈ J ↔ (z = e ∨ z ∈ P.edgeSet) ∧ v ∈ z) ∧
      J.card = P.degree v + (if v ∈ e then 1 else 0) := by
  by_cases hv : v ∈ e
  · have hn : e ∉ P.incidenceFinset v := by
      intro hm
      exact hne ((P.mem_incidenceFinset v e).mp hm).1
    refine ⟨insert e (P.incidenceFinset v),?_,?_⟩
    · intro z
      rw [Finset.mem_insert, P.mem_incidenceFinset v z]
      change (z = e ∨ z ∈ P.edgeSet ∧ v ∈ z) ↔ _
      exact ⟨fun
        | .inl hz => ⟨.inl hz, hz.symm ▸ hv⟩
        | .inr hz => ⟨.inr hz.1, hz.2⟩,
        fun hz => hz.1.imp_right fun h => ⟨h,hz.2⟩⟩
    · rw [Finset.card_insert_of_notMem hn, card_incidenceFinset_eq_degree, if_pos hv]
  · refine ⟨P.incidenceFinset v,?_,by simp [hv]⟩
    intro z
    rw [P.mem_incidenceFinset v z]
    change (z ∈ P.edgeSet ∧ v ∈ z) ↔ _
    refine ⟨fun hz => ⟨.inr hz.1, hz.2⟩, fun hz => ⟨?_,hz.2⟩⟩
    exact hz.1.resolve_left (fun he => hv (he ▸ hz.2))

lemma oneExchange {n : ℕ} (P Q : SimpleGraph (Fin n))
    (x y : Sym2 (Fin n)) (hx : x ∉ P.edgeSet) (hy : y ∉ Q.edgeSet)
    (heq : ∀ z, (z = x ∨ z ∈ P.edgeSet) ↔ (z = y ∨ z ∈ Q.edgeSet)) (v : Fin n) :
    Pᶜ.degree v + (if v ∈ y then 1 else 0) =
      Qᶜ.degree v + (if v ∈ x then 1 else 0) := by
  obtain ⟨I,hi,ci⟩ := incidencePlus P x hx v
  obtain ⟨J,hj,cj⟩ := incidencePlus Q y hy v
  have h : I = J := Finset.ext (fun z => by rw [hi, hj, heq])
  have hp := P.degree_lt_card_verts v
  have hq := Q.degree_lt_card_verts v
  rw [P.degree_compl, Q.degree_compl]
  rw [h] at ci
  omega

lemma restoreSlot {V : Type} (m : ℕ) (E K : Set V) (B : ℕ → Finset V)
    (a : ℕ → V) (i : ℕ) (hi : i < m)
    (ha : a i ∈ B i) (hk : a i ∉ K)
    (hp : ∀ j k, j < k → k < m → Disjoint (B j) (B k))
    (h : ∀ e, e ∈ E ↔ e ∈ K ∨ ∃ j < m, e ∈ B j ∧ e ≠ a j) :
    a i ∉ E ∧ (∀ e, (e = a i ∨ e ∈ E) ↔
      e ∈ K ∨ e ∈ B i ∨ ∃ j < m, j ≠ i ∧ e ∈ B j ∧ e ≠ a j) := by
  constructor
  · intro he
    obtain ⟨j,hj,hb,hne⟩ := ((h _).mp he).resolve_left hk
    rcases Nat.lt_trichotomy i j with hl|hl|hl
    · exact Finset.disjoint_left.mp (hp i j hl hj) ha hb
    · subst j; exact hne rfl
    · exact Finset.disjoint_left.mp (hp j i hl hi) hb ha
  · intro e
    rw [h e]
    constructor
    · rintro (rfl|hk'|⟨j,hj,hb,hne⟩)
      · exact .inr (.inl ha)
      · exact .inl hk'
      by_cases he : j = i
      · exact .inr (.inl (he ▸ hb))
      · exact .inr (.inr ⟨j,hj,he,hb,hne⟩)
    · rintro (hk'|hb|⟨j,hj,_,hb,hne⟩)
      · exact .inr (.inl hk')
      · by_cases he : e = a i
        · exact .inl he
        · exact .inr (.inr ⟨i,hi,hb,he⟩)
      · exact .inr (.inr ⟨j,hj,hb,hne⟩)

lemma sweep {n : ℕ} (P : (ℕ → Bool) → SimpleGraph (Fin n)) (u : ℕ → Fin n)
    (hu : ∀ v, ∃ i < n, u i = v)
    (step : ∀ i < n-1, ∀ b, ∃ b',
      (∀ j < i, (P b)ᶜ.degree (u j) = (P b')ᶜ.degree (u j)) ∧
      (P b)ᶜ.degree (u i) % 2 ≠ (P b')ᶜ.degree (u i) % 2) :
    ∃ b, ∀ v, Even ((P b)ᶜ.degree v) := by
  have pre : ∀ m ≤ n-1, ∃ b, ∀ j < m, (P b)ᶜ.degree (u j) % 2 = 0 := by
    intro m
    induction m with
    | zero => exact fun _ => ⟨fun _ => false, by intro i hi; omega⟩
    | succ m ih =>
      intro hm
      obtain ⟨b,hb⟩ := ih (by omega)
      by_cases he : (P b)ᶜ.degree (u m) % 2 = 0
      · refine ⟨b,?_⟩
        intro j hj
        by_cases h : j = m
        · exact h ▸ he
        · exact hb j (by omega)
      · obtain ⟨d,hpre,hflip⟩ := step m (by omega) b
        refine ⟨d,?_⟩
        intro j hj
        by_cases h : j = m
        · subst j; omega
        · rw [← hpre j (by omega)]
          exact hb j (by omega)
  obtain ⟨b,hb⟩ := pre (n-1) (by omega)
  have last : ∀ w, Odd ((P b)ᶜ.degree w) → w = u (n-1) := by
    intro w hw
    obtain ⟨i,hi,rfl⟩ := hu w
    by_cases hip : i < n-1
    · have hc := hb i hip
      have ho := Nat.odd_iff.mp hw
      omega
    · rw [show i = n-1 by omega]
  refine ⟨b,?_⟩
  intro v
  by_contra hnodd
  have hv := Nat.not_even_iff_odd.mp hnodd
  obtain ⟨w,hw,hw'⟩ := (P b)ᶜ.exists_ne_odd_degree_of_exists_odd_degree v hv
  exact hw ((last w hw').trans (last v hv).symm)

lemma orientStars {n : ℕ} (P : (ℕ → Bool) → SimpleGraph (Fin n))
    (u c : ℕ → Fin n) (K : Set (Sym2 (Fin n))) (B : ℕ → Finset (Sym2 (Fin n)))
    (hu : ∀ v, ∃ i < n, u i = v) (hinj : ∀ i < n, ∀ j < n, u i = u j → i = j)
    (hc : ∀ i < n-1, u i ≠ c i)
    (ha : ∀ i < n-1, s(c i, u i) ∈ B i ∧ s(c i, u (i+1)) ∈ B i)
    (hk : ∀ i < n-1, ∀ e ∈ B i, e ∉ K)
    (hp : ∀ j k, j < k → k < n-1 → Disjoint (B j) (B k))
    (h : ∀ (b : ℕ → Bool) e, e ∈ (P b).edgeSet ↔ e ∈ K ∨
      ∃ j < n-1, e ∈ B j ∧ e ≠ s(c j, u (if b j then j+1 else j))) :
    ∃ b, ∀ v, Even ((P b)ᶜ.degree v) := by
  apply sweep P u hu
  intro i hi b
  let d := fun j => if j = i then !(b j) else b j
  let a := fun (f : ℕ → Bool) (j : ℕ) => s(c j, u (if f j then j+1 else j))
  have hm : ∀ f, a f i ∈ B i := by
    intro f
    unfold a
    split
    · exact (ha i hi).2
    · exact (ha i hi).1
  obtain ⟨nb,hb⟩ := restoreSlot (n-1) (P b).edgeSet K B (a b) i hi
    (hm b) (hk i hi _ (hm b)) hp (h b)
  obtain ⟨nd,hd⟩ := restoreSlot (n-1) (P d).edgeSet K B (a d) i hi
    (hm d) (hk i hi _ (hm d)) hp (h d)
  have heq : ∀ z, (z = a b i ∨ z ∈ (P b).edgeSet) ↔
      (z = a d i ∨ z ∈ (P d).edgeSet) := by
    intro z
    rw [hb,hd]
    apply or_congr_right'
    intro _
    apply or_congr_right'
    intro _
    constructor
    · rintro ⟨j,hj,hji,hz,hn⟩
      have hag : a d j = a b j := by simp [a,d,hji]
      exact ⟨j,hj,hji,hz,by rwa [hag]⟩
    · rintro ⟨j,hj,hji,hz,hn⟩
      have hag : a d j = a b j := by simp [a,d,hji]
      exact ⟨j,hj,hji,hz,by rwa [← hag]⟩
  have he := oneExchange (P b) (P d) (a b i) (a d i) nb nd heq
  refine ⟨d,?_,?_⟩
  · intro j hj
    have hx : u j ≠ u i := fun hji => (Nat.ne_of_lt hj) (hinj j (by omega) i (by omega) hji)
    have hy : u j ≠ u (i+1) := by
      intro hji
      have := hinj j (by omega) (i+1) (by omega) hji
      omega
    have eq := he (u j)
    cases hv : b i <;> simp [a,d,hv,Sym2.mem_iff,hx,hy] at eq <;> exact eq
  · have hx : u i ≠ u (i+1) := by
      intro hji
      have := hinj i (by omega) (i+1) (by omega) hji
      omega
    have eq := he (u i)
    have hm' : ∀ f, u i ∈ a f i ↔ f i = false := by
      intro f
      cases hv : f i <;> simp [a,hv,Sym2.mem_iff,hx,hc i hi]
    cases hv : b i
    · have h1 : u i ∈ a b i := (hm' b).mpr hv
      have h2 : u i ∉ a d i := by rw [hm']; simp [d,hv]
      rw [if_neg h2, if_pos h1] at eq
      omega
    · have h1 : u i ∉ a b i := by rw [hm']; simp [hv]
      have h2 : u i ∈ a d i := (hm' d).mpr (by simp [d,hv])
      rw [if_pos h2, if_neg h1] at eq
      omega

theorem main : H1 → H2 → OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2.H1 := by
  intro h1 h2 d hd η hη hη'
  obtain ⟨N,hN⟩ := h1 d hd η hη hη'
  refine ⟨N+1,?_⟩
  intro n hn G S T hs hsize ht p q hpl hpu hg _hcodeg
  have hpos : 0 < n := by omega
  obtain ⟨u,C,D,L,A,W,h,hu,hui,huA,hK,hD,hKD,hmax,hroom,o,g,hg0,ho,hav,hblocks,hC,hsh⟩ :=
    hN n (by omega) hpos G S T hs hsize ht hpl hpu hg
  obtain ⟨c,R,hstars⟩ := h2 n d hpos D L A W h hroom
  let K := ⨆ k : S, C k
  have hreal := liftStatic T u C D A W h o g hui huA hKD
    (fun i hi => (hroom.2.2.2 i hi).2.2.1) hg0 ho hav hblocks hC hsh c R hstars
  let B := fun i => (A i ∪ R i).image (fun v => s(c i, v))
  let f := fun b => Classical.choose (hreal b)
  let P := fun b => ⨆ k : S, (T k).map (f b k)
  have hf := fun b => Classical.choose_spec (hreal b)
  have hB : ∀ i < n-1, ∀ e ∈ B i, e ∈ D.edgeSet := by
    intro i hi e he
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp he
    exact (hstars.1 i hi).2.2.2 v hv
  have hkc : ∀ i < n-1, ∀ e ∈ B i, e ∉ K.edgeSet :=
    fun i hi e he hk => Set.disjoint_left.mp hKD hk (hB i hi e he)
  have hanchors : ∀ i < n-1, s(c i, u i) ∈ B i ∧ s(c i, u (i+1)) ∈ B i := by
    intro i hi
    exact ⟨Finset.mem_image.mpr ⟨u i, Finset.mem_union_left _ (huA i hi).1, rfl⟩,
      Finset.mem_image.mpr ⟨u (i+1), Finset.mem_union_left _ (huA i hi).2, rfl⟩⟩
  have hne : ∀ i < n-1, u i ≠ c i := by
    intro i hi
    have he : D.Adj (c i) (u i) := hB i hi _ (hanchors i hi).1
    exact he.ne.symm
  have hmap : ∀ (b : ℕ → Bool) e, e ∈ (P b).edgeSet ↔ e ∈ K.edgeSet ∨
      ∃ i < n-1, e ∈ B i ∧ e ≠ s(c i, u (if b i then i+1 else i)) :=
    fun b => (hf b).2.2
  obtain ⟨b,hpar⟩ :=
    orientStars P u c K.edgeSet B hu hui hne hanchors hkc hstars.2 hmap
  have hk : K ≤ P b := edgeSet_subset_edgeSet.mp (fun e he => (hmap b e).mpr (.inl he))
  have hg' : P b ≤ G := by
    apply edgeSet_subset_edgeSet.mp
    intro e he
    rcases (hmap b e).mp he with hke|⟨i,hi,hev,_⟩
    · exact edgeSet_mono hK hke
    · exact edgeSet_mono hD (hB i hi e hev)
  have hsm : G \ P b ≤ G \ K := by
    intro v w hv
    exact ⟨hv.1, fun h' => hv.2 (hk h')⟩
  refine ⟨f b,(hf b).1,(hf b).2.1,hg',?_,hpar⟩
  intro v
  exact (Nat.cast_le.mpr (degree_le_of_le (v := v) hsm)).trans (hmax v)

end OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R1
