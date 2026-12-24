import OMAStatements.S_mo_414783

open OMA.S_mo_414783

private theorem glue {K : Type} [Field K] (S T : Set K) (P : K → K → Prop)
    (L : Finset (K × K))
    (h : ∀ A B : Finset K, (∀ x ∈ A, x ∈ S) → (∀ y ∈ B, y ∈ T) →
      ∃ p ∈ L, P p.1 p.2 ∧ Match S T A B p.1 p.2) :
    ∃ m c, P m c ∧ (∀ x ∈ S, m*x+c ∈ T) ∧ ∀ y ∈ T, ∃ x ∈ S, m*x+c = y := by
  classical
  induction L using Finset.induction_on with
  | empty =>
    obtain ⟨p,hp,_⟩ := h ∅ ∅ (by simp) (by simp)
    simp at hp
  | @insert p L _ ih =>
    by_cases hp : P p.1 p.2 ∧ (∀ x ∈ S, p.1*x+p.2 ∈ T) ∧
        ∀ y ∈ T, ∃ x ∈ S, p.1*x+p.2 = y
    · exact ⟨_,_,hp⟩
    apply ih
    intro A B ha hb
    by_contra hn
    have force := fun (C D : Finset K) (hc : ∀ x ∈ C, x ∈ S)
        (hd : ∀ y ∈ D, y ∈ T) => h (A ∪ C) (B ∪ D)
          (fun x hx => (Finset.mem_union.mp hx).elim (ha x) (hc x))
          (fun y hy => (Finset.mem_union.mp hy).elim (hb y) (hd y))
    have all : ∀ C D : Finset K, (∀ x ∈ C, x ∈ S) → (∀ y ∈ D, y ∈ T) →
        P p.1 p.2 ∧ Match S T C D p.1 p.2 := by
      intro C D hc hd
      obtain ⟨q,hq,hP,hl,hr⟩ := force C D hc hd
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact ⟨hP, fun x hx => hl x (Finset.mem_union_right _ hx),
          fun y hy => hr y (Finset.mem_union_right _ hy)⟩
      · exact (hn ⟨q,hq,hP,fun x hx => hl x (Finset.mem_union_left _ hx),
          fun y hy => hr y (Finset.mem_union_left _ hy)⟩).elim
    exact hp ⟨(all ∅ ∅ (by simp) (by simp)).1,
      fun x hx => (all {x} ∅ (by simpa) (by simp)).2.1 x (by simp),
      fun y hy => (all ∅ {y} (by simp) (by simpa)).2.2 y (by simp)⟩

theorem OMA.solution : type_of% @OMA.S_mo_414783.main := by
  classical
  intro K _ S T a b _ _ hab U V
  constructor
  · intro h
    let f := fun u v : K => ((u-v)/(a-b), u - (u-v)/(a-b)*a)
    suffices g : ∃ m c : K, (m ≠ 0 ∧ m*a+c ∈ U ∧ m*b+c ∈ V) ∧
        (∀ x ∈ S, m*x+c ∈ T) ∧ ∀ y ∈ T, ∃ x ∈ S, m*x+c = y by
      obtain ⟨m,c,⟨hm,hu,hv⟩,rest⟩ := g
      exact ⟨m,c,hm,hu,hv,rest⟩
    apply glue S T (fun m c => m ≠ 0 ∧ m*a+c ∈ U ∧ m*b+c ∈ V)
      (U.biUnion fun u => V.image (f u))
    intro A B ha hb
    obtain ⟨m,c,hm,hu,hv,hmatch⟩ := h A B ha hb
    refine ⟨(m,c),Finset.mem_biUnion.mpr ⟨_,hu,Finset.mem_image.mpr
      ⟨_,hv,?_⟩⟩,⟨hm,hu,hv⟩,hmatch⟩
    have e : (m*a+c-(m*b+c))/(a-b) = m :=
      (div_eq_iff (sub_ne_zero.mpr hab)).mpr (by ring)
    dsimp [f]
    rw [e, add_sub_cancel_left]
  · rintro ⟨m,c,hm,hu,hv,hl,hr⟩ A B ha hb
    exact ⟨m,c,hm,hu,hv,fun x hx => hl x (ha x hx),fun y hy => hr y (hb y hy)⟩
