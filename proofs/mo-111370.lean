import OMAStatements.S_mo_111370
import Mathlib

-- Problem: mo-111370
-- Upstream: https://mathoverflow.net/questions/111370
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_111370

mutual
theorem OMA.treeIrr {A : Type} {l : A → A → Prop} (h : ∀ a, ¬ l a a) :
    ∀ x : HFTree A, ¬ treeLt l x x
  | .atom a => by rw [treeLt]; exact h a
  | .node xs => by rw [treeLt]; exact OMA.listIrr h xs
theorem OMA.listIrr {A : Type} {l : A → A → Prop} (h : ∀ a, ¬ l a a) :
    ∀ x : List (HFTree A), ¬ listLt l x x
  | [] => by rw [listLt]; exact id
  | x :: xs => by
    rw [listLt]
    rintro (h1 | ⟨_, h1⟩)
    · exact OMA.treeIrr h x h1
    · exact OMA.listIrr h xs h1
end

mutual
theorem OMA.treeTrans {A : Type} {l : A → A → Prop} (h : ∀ a b c, l a b → l b c → l a c) :
    ∀ x y z : HFTree A, treeLt l x y → treeLt l y z → treeLt l x z
  | .atom a, .atom b, .atom c => by simp only [treeLt]; exact h a b c
  | .atom a, .atom b, .node c => by simp [treeLt]
  | .atom a, .node b, .node c => by simp [treeLt]
  | .atom a, .node b, .atom c => by simp [treeLt]
  | .node a, .atom b, .atom c => by simp [treeLt]
  | .node a, .atom b, .node c => by simp [treeLt]
  | .node a, .node b, .atom c => by simp [treeLt]
  | .node a, .node b, .node c => by simp only [treeLt]; exact OMA.listTrans h a b c
theorem OMA.listTrans {A : Type} {l : A → A → Prop} (h : ∀ a b c, l a b → l b c → l a c) :
    ∀ x y z : List (HFTree A), listLt l x y → listLt l y z → listLt l x z
  | [], [], _ => by simp [listLt]
  | [], _ :: _, [] => by simp [listLt]
  | [], _ :: _, _ :: _ => by simp [listLt]
  | _ :: _, [], _ => by simp [listLt]
  | _ :: _, _ :: _, [] => by simp [listLt]
  | x :: xs, y :: ys, z :: zs => by
    simp only [listLt]
    rintro (h1 | ⟨e1, h1⟩) (h2 | ⟨e2, h2⟩)
    · exact Or.inl (OMA.treeTrans h x y z h1 h2)
    · exact Or.inl (e2 ▸ h1)
    · exact Or.inl (e1 ▸ h2)
    · exact Or.inr ⟨e1.trans e2, OMA.listTrans h xs ys zs h1 h2⟩
end

mutual
theorem OMA.treeTri {A : Type} {l : A → A → Prop} (h : ∀ a b, l a b ∨ a = b ∨ l b a) :
    ∀ x y : HFTree A, treeLt l x y ∨ x = y ∨ treeLt l y x
  | .atom a, .atom b => by simp only [treeLt, HFTree.atom.injEq]; exact h a b
  | .atom a, .node b => by simp [treeLt]
  | .node a, .atom b => by simp [treeLt]
  | .node a, .node b => by simp only [treeLt, HFTree.node.injEq]; exact OMA.listTri h a b
theorem OMA.listTri {A : Type} {l : A → A → Prop} (h : ∀ a b, l a b ∨ a = b ∨ l b a) :
    ∀ x y : List (HFTree A), listLt l x y ∨ x = y ∨ listLt l y x
  | [], [] => by simp
  | [], _ :: _ => by simp [listLt]
  | _ :: _, [] => by simp [listLt]
  | x :: xs, y :: ys => by
    simp only [listLt]
    rcases OMA.treeTri h x y with h1 | h1 | h1
    · exact Or.inl (Or.inl h1)
    · subst h1
      rcases OMA.listTri h xs ys with h2 | h2 | h2
      · exact Or.inl (Or.inr ⟨rfl, h2⟩)
      · exact Or.inr (Or.inl (by rw [h2]))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, h2⟩))
    · exact Or.inr (Or.inr (Or.inl h1))
end

mutual
theorem OMA.treeAct {A : Type} {l : A → A → Prop} (π : OrderAut A l) :
    ∀ x y : HFTree A, treeLt l x y → treeLt l (actTree π x) (actTree π y)
  | .atom a, .atom b => by simp only [treeLt, actTree]; exact (π.map_lt a b).1
  | .atom a, .node b => by simp [treeLt, actTree]
  | .node a, .atom b => by simp [treeLt]
  | .node a, .node b => by simp only [treeLt, actTree]; exact OMA.listAct π a b
theorem OMA.listAct {A : Type} {l : A → A → Prop} (π : OrderAut A l) :
    ∀ x y : List (HFTree A), listLt l x y → listLt l (x.map (actTree π)) (y.map (actTree π))
  | [], [] => by simp [listLt]
  | [], _ :: _ => by simp [listLt]
  | _ :: _, [] => by simp [listLt]
  | x :: xs, y :: ys => by
    simp only [listLt, List.map_cons]
    rintro (h1 | ⟨e, h1⟩)
    · exact Or.inl (OMA.treeAct π x y h1)
    · exact Or.inr ⟨by rw [e], OMA.listAct π xs ys h1⟩
end

theorem OMA.treeGLO {A : Type} {l : A → A → Prop} (h : GlobalLinearOrder A l) :
    GlobalLinearOrder (HFTree A) (treeLt l) :=
  ⟨fun x _ => OMA.treeIrr (fun a => h.1 a trivial) x,
   fun x y z _ _ _ => OMA.treeTrans (fun a b c => h.2.1 a b c trivial trivial trivial) x y z,
   fun x y _ _ => OMA.treeTri (fun a b => h.2.2 a b trivial trivial) x y⟩

def OMA.invAut {A : Type} {l : A → A → Prop} (π : OrderAut A l) : OrderAut A l where
  toFun := π.invFun
  invFun := π.toFun
  left_inv := π.right_inv
  right_inv := π.left_inv
  map_lt a b := by
    have := π.map_lt (π.invFun a) (π.invFun b)
    rw [π.right_inv, π.right_inv] at this
    exact this.symm

theorem OMA.noWO {A : Type} {l : A → A → Prop} (E : List A)
    (H : ∃ (S : A → Prop) (x₀ : A) (π : OrderAut A l), S x₀ ∧ FixesList π E ∧
      (∀ a, S a → S (π.toFun a) ∧ S (π.invFun a) ∧ π.toFun a ≠ a))
    (wo : HFTree A → HFTree A → Prop) (hs : IsSymTreeRel l E wo) :
    ¬ GlobalWellOrder (HFTree A) wo := by
  rintro ⟨hl, hw⟩
  obtain ⟨S, x₀, π, hx, hf, hS⟩ := H
  have key : ∀ t : HFTree A, ∀ a, t = HFTree.atom a → S a → False := by
    intro t
    induction t using hw.induction with
    | _ t ih =>
      intro a e ha
      subst e
      obtain ⟨h1, h2, h3⟩ := hS a ha
      rcases hl.2.2 (HFTree.atom (π.toFun a)) (HFTree.atom a) trivial trivial with h | h | h
      · exact ih _ h _ rfl h1
      · exact h3 (HFTree.atom.inj h)
      · have hi : FixesList (OMA.invAut π) E := by
          intro e he
          have h4 := π.left_inv e
          rw [hf e he] at h4
          exact h4
        have h5 := hs (OMA.invAut π) hi _ _ h
        simp only [actTree, OMA.invAut, π.left_inv] at h5
        exact ih _ h5 _ rfl h2
  exact key _ x₀ rfl hx

theorem OMA.lexGLO : GlobalLinearOrder (Int × Int) lexLt := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a, b⟩ _ h
    simp only [lexLt] at h
    omega
  · rintro ⟨a, b⟩ ⟨c, d⟩ ⟨e, f⟩ _ _ _ h1 h2
    simp only [lexLt] at *
    omega
  · rintro ⟨a, b⟩ ⟨c, d⟩ _ _
    simp only [lexLt, Prod.mk.injEq]
    omega

theorem OMA.bd (E : List (Int × Int)) : ∃ n : Int, ∀ e, e ∈ E → e.1 < n := by
  induction E with
  | nil => exact ⟨0, fun e he => by cases he⟩
  | cons a E ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨max n (a.1 + 1), fun e he => ?_⟩
    rcases List.mem_cons.1 he with h | h
    · subst h; omega
    · have := hn e h
      omega

def OMA.shift (n : Int) : OrderAut (Int × Int) lexLt where
  toFun p := (p.1, if p.1 = n then p.2 + 1 else p.2)
  invFun p := (p.1, if p.1 = n then p.2 - 1 else p.2)
  left_inv := by
    rintro ⟨a, b⟩
    simp only [Prod.mk.injEq, true_and]
    split <;> omega
  right_inv := by
    rintro ⟨a, b⟩
    simp only [Prod.mk.injEq, true_and]
    split <;> omega
  map_lt := by
    rintro ⟨a, b⟩ ⟨c, d⟩
    simp only [lexLt]
    split <;> split <;> omega

theorem OMA.lexNo (E : List (Int × Int)) :
    ∃ (S : Int × Int → Prop) (x₀ : Int × Int) (π : OrderAut (Int × Int) lexLt),
      S x₀ ∧ FixesList π E ∧
      (∀ a, S a → S (π.toFun a) ∧ S (π.invFun a) ∧ π.toFun a ≠ a) := by
  obtain ⟨n, hn⟩ := OMA.bd E
  refine ⟨fun p => p.1 = n, (n, 0), OMA.shift n, rfl, ?_, ?_⟩
  · rintro ⟨a, b⟩ he
    have h : a < n := hn _ he
    have h' : a ≠ n := by omega
    simp [OMA.shift, h']
  · rintro ⟨a, b⟩ h
    have h' : a = n := h
    refine ⟨h, h, ?_⟩
    simp only [OMA.shift, h', if_true, ne_eq, Prod.mk.injEq, true_and]
    omega

theorem OMA.chain (U : Type) (rank : U → Nat) (I : Type) (c : I → LinOrdCond U rank) (B : Nat)
    (hc : ∀ i j : I, Extends (c i) (c j) ∨ Extends (c j) (c i))
    (hB : ∀ i : I, (c i).bound ≤ B) :
    ∃ p : LinOrdCond U rank, ∀ i : I, Extends p (c i) := by
  have two : ∀ i j, ∃ k, Extends (c k) (c i) ∧ Extends (c k) (c j) := by
    intro i j
    have r : ∀ i, Extends (c i) (c i) := fun i => ⟨fun _ h => h, fun _ _ _ _ => Iff.rfl⟩
    rcases hc i j with h | h
    · exact ⟨i, r i, h⟩
    · exact ⟨j, h, r j⟩
  have coh : ∀ i x y, (c i).dom x → (c i).dom y →
      ((∃ j, (c j).dom x ∧ (c j).dom y ∧ (c j).lt x y) ↔ (c i).lt x y) := by
    intro i x y hx hy
    constructor
    · rintro ⟨j, h1, h2, h3⟩
      obtain ⟨k, hi, hj⟩ := two i j
      exact (hi.2 x y hx hy).1 ((hj.2 x y h1 h2).2 h3)
    · exact fun h => ⟨i, hx, hy, h⟩
  refine ⟨⟨fun x => ∃ i, (c i).dom x,
    fun x y => ∃ j, (c j).dom x ∧ (c j).dom y ∧ (c j).lt x y, B, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro x ⟨i, hi⟩
    exact Nat.lt_of_lt_of_le ((c i).dom_bounded x hi) (hB i)
  · rintro x _ ⟨j, h1, _, h3⟩
    exact (c j).isLin.1 x h1 h3
  · rintro x y z _ _ _ ⟨i, h1, h2, h3⟩ ⟨j, h4, h5, h6⟩
    obtain ⟨k, hi, hj⟩ := two i j
    exact ⟨k, hi.1 _ h1, hj.1 _ h5, (c k).isLin.2.1 x y z (hi.1 _ h1) (hi.1 _ h2) (hj.1 _ h5)
      ((hi.2 _ _ h1 h2).2 h3) ((hj.2 _ _ h4 h5).2 h6)⟩
  · rintro x y ⟨i, h1⟩ ⟨j, h2⟩
    obtain ⟨k, hi, hj⟩ := two i j
    have h3 := hi.1 _ h1
    have h4 := hj.1 _ h2
    rcases (c k).isLin.2.2 x y h3 h4 with h | h | h
    · exact Or.inl ⟨k, h3, h4, h⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨k, h4, h3, h⟩)
  · exact fun i => ⟨fun x h => ⟨i, h⟩, fun x y hx hy => coh i x y hx hy⟩

/-- Put an ordered piece `D` on top of a condition. -/
theorem OMA.glue (U : Type) (rank : U → Nat) (p : LinOrdCond U rank) (D : U → Prop)
    (l : U → U → Prop) (B : Nat) (hD : ∀ x, D x → ¬ p.dom x) (hB : ∀ x, D x → rank x < B)
    (hl : StrictLinearOrderOn D l) :
    ∃ q : LinOrdCond U rank, Extends q p ∧ (∀ x, D x → q.dom x) ∧
      (∀ x y, p.dom x → D y → q.lt x y) ∧ (∀ x y, D x → D y → (q.lt x y ↔ l x y)) := by
  refine ⟨⟨fun x => p.dom x ∨ D x,
    fun x y => (p.dom x ∧ p.dom y ∧ p.lt x y) ∨ (p.dom x ∧ D y) ∨ (D x ∧ D y ∧ l x y),
    p.bound + B, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro x (h | h)
    · have := p.dom_bounded x h
      omega
    · have := hB x h
      omega
  · rintro x _ (⟨h, _, h2⟩ | ⟨h, h2⟩ | ⟨h, _, h2⟩)
    · exact p.isLin.1 x h h2
    · exact hD x h2 h
    · exact hl.1 x h h2
  · rintro x y z _ _ _ (⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩) (⟨g1, g2, g3⟩ | ⟨g1, g2⟩ | ⟨g1, g2, g3⟩)
    · exact Or.inl ⟨h1, g2, p.isLin.2.1 x y z h1 h2 g2 h3 g3⟩
    · exact Or.inr (Or.inl ⟨h1, g2⟩)
    · exact (hD y g1 h2).elim
    · exact (hD y h2 g1).elim
    · exact (hD y h2 g1).elim
    · exact Or.inr (Or.inl ⟨h1, g2⟩)
    · exact (hD y h2 g1).elim
    · exact (hD y h2 g1).elim
    · exact Or.inr (Or.inr ⟨h1, g2, hl.2.1 x y z h1 h2 g2 h3 g3⟩)
  · rintro x y (h | h) (g | g)
    · rcases p.isLin.2.2 x y h g with k | k | k
      · exact Or.inl (Or.inl ⟨h, g, k⟩)
      · exact Or.inr (Or.inl k)
      · exact Or.inr (Or.inr (Or.inl ⟨g, h, k⟩))
    · exact Or.inl (Or.inr (Or.inl ⟨h, g⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨g, h⟩)))
    · rcases hl.2.2 x y h g with k | k | k
      · exact Or.inl (Or.inr (Or.inr ⟨h, g, k⟩))
      · exact Or.inr (Or.inl k)
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨g, h, k⟩)))
  · exact fun x h => Or.inl h
  · intro x y hx hy
    constructor
    · rintro (⟨_, _, h⟩ | ⟨_, h⟩ | ⟨h, _⟩)
      · exact h
      · exact (hD y h hy).elim
      · exact (hD x h hx).elim
    · exact fun h => Or.inl ⟨hx, hy, h⟩
  · exact fun x h => Or.inr h
  · exact fun x y h g => Or.inr (Or.inl ⟨h, g⟩)
  · intro x y hx hy
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, h⟩)
      · exact (hD x hx h).elim
      · exact (hD x hx h).elim
      · exact h
    · exact fun h => Or.inr (Or.inr ⟨hx, hy, h⟩)

theorem OMA.congrWO {U : Type} {D : U → Prop} {l m : U → U → Prop}
    (h : ∀ x y, D x → D y → (m x y ↔ l x y)) (hl : WellOrderOn D l) : WellOrderOn D m := by
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hl
  refine ⟨⟨fun x hx g => h1 x hx ((h x x hx hx).1 g), ?_, ?_⟩, ?_⟩
  · intro x y z hx hy hz g1 g2
    exact (h x z hx hz).2 (h2 x y z hx hy hz ((h x y hx hy).1 g1) ((h y z hy hz).1 g2))
  · intro x y hx hy
    rw [h x y hx hy, h y x hy hx]
    exact h3 x y hx hy
  · exact Subrelation.wf (fun {a b} g => ⟨g.1, g.2.1, (h a b g.1 g.2.1).1 g.2.2⟩) h4

theorem OMA.part2 (U : Type) (rank : U → Nat) (ltG : U → U → Prop)
    (code : ∀ (r : Nat) (x : U), rank x ≤ r → U) (goodRank : Nat → Nat)
    (hG : GlobalLinearOrder U ltG)
    (hr : ∀ r x (hx : rank x ≤ r), rank (code r x hx) = r)
    (hi : ∀ r x y (hx : rank x ≤ r) (hy : rank y ≤ r), code r x hx = code r y hy → x = y)
    (hg : ∀ k, k ≤ goodRank k ∧ WellOrderOn (fun u => rank u = goodRank k) ltG) :
    ∃ wo : U → U → Prop, GlobalWellOrder U wo := by
  let wo : U → U → Prop := fun x y => rank x < rank y ∨
    ∃ (k : Nat) (hx : rank x ≤ goodRank k) (hy : rank y ≤ goodRank k),
      rank x = k ∧ rank y = k ∧ ltG (code _ x hx) (code _ y hy)
  refine ⟨wo, ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro x _ (h | ⟨k, _, _, _, _, h⟩)
    · omega
    · exact hG.1 _ trivial h
  · rintro x y z _ _ _ (h | ⟨k, hx, hy, e1, e2, h⟩) (g | ⟨k', hy', hz, e3, e4, g⟩)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · have : k = k' := by omega
      subst this
      exact Or.inr ⟨k, hx, hz, e1, e4, hG.2.1 _ _ _ trivial trivial trivial h g⟩
  · intro x y _ _
    rcases Nat.lt_trichotomy (rank x) (rank y) with h | h | h
    · exact Or.inl (Or.inl h)
    · have hx := (hg (rank x)).1
      have hy : rank y ≤ goodRank (rank x) := Nat.le_trans (Nat.le_of_eq h.symm) hx
      rcases hG.2.2 (code _ x hx) (code _ y hy) trivial trivial with g | g | g
      · exact Or.inl (Or.inr ⟨rank x, hx, hy, rfl, h.symm, g⟩)
      · exact Or.inr (Or.inl (hi _ _ _ _ _ g))
      · exact Or.inr (Or.inr (Or.inr ⟨rank x, hy, hx, h.symm, rfl, g⟩))
    · exact Or.inr (Or.inr (Or.inl h))
  · have key : ∀ k x, rank x = k → Acc wo x := by
      intro k
      induction k using Nat.strongRecOn with
      | _ k ih =>
        have inner : ∀ u x (hx : rank x ≤ goodRank k), rank x = k → code _ x hx = u → Acc wo x := by
          intro u
          induction u using (hg k).2.2.induction with
          | _ u ih2 =>
            intro x hx e1 e2
            refine Acc.intro x ?_
            rintro y (h | ⟨k', hy, hx', e3, e4, h⟩)
            · exact ih (rank y) (by omega) y rfl
            · have : k' = k := by omega
              subst this
              subst e2
              exact ih2 _ ⟨hr _ _ _, hr _ _ _, h⟩ y hy e3 rfl
        exact fun x e => inner _ x (Nat.le_trans (Nat.le_of_eq e) (hg k).1) e rfl
    exact ⟨fun x => key _ x rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_111370.main := by
  refine ⟨fun U rank => ⟨?_, ?_, OMA.chain U rank, ?_, ?_⟩, OMA.part2, ?_, ?_⟩
  · exact fun p => ⟨fun _ h => h, fun _ _ _ _ => Iff.rfl⟩
  · exact fun p q r h g => ⟨fun x hx => h.1 x (g.1 x hx), fun x y hx hy =>
      (h.2 x y (g.1 x hx) (g.1 y hy)).trans (g.2 x y hx hy)⟩
  · intro p x hx
    obtain ⟨q, h1, h2, h3, _⟩ := OMA.glue U rank p (fun u => u = x) (fun _ _ => False)
      (rank x + 1) (fun u e => by subst e; exact hx) (fun u e => by subst e; omega)
      ⟨fun _ _ h => h, fun _ _ _ _ _ _ h _ => h, fun a b ha hb => Or.inr (Or.inl (ha.trans hb.symm))⟩
    exact ⟨q, h1, h2 x rfl, fun y hy => h3 y x hy rfl⟩
  · intro p r ltR hr hw
    obtain ⟨q, h1, h2, _, h4⟩ := OMA.glue U rank p (fun u => rank u = r) ltR (r + 1)
      (fun u (e : rank u = r) hu => by have := p.dom_bounded u hu; omega)
      (fun u (e : rank u = r) => by omega) hw.1
    exact ⟨q, h1, h2, OMA.congrWO h4 hw⟩
  · intro A l h
    exact ⟨⟨OMA.treeGLO h, fun π _ => OMA.treeAct π⟩, fun H E wo hs => OMA.noWO E (H E) wo hs⟩
  · exact ⟨OMA.lexGLO, OMA.treeGLO OMA.lexGLO, fun π _ => OMA.treeAct π,
      fun E wo hs => OMA.noWO E (OMA.lexNo E) wo hs⟩
