import OMAStatements.S_mo_350778
import Mathlib

namespace OMA_H_S
open OMA.S_mo_350778 Cardinal

variable {L : Sig}

def fEq : Form L Empty Empty Empty :=
  .allI (.allA (.allA (.allB (.allB (.imp (.edge none (some none) (some none))
    (.imp (.edge none none none) (.iffF (.eqA (some none) none) (.eqB (some none) none))))))))

def fRel (i : Fin L.nr) : Form L Empty Empty Empty :=
  .allI (.block (L.r i) (.imp (.meet (L.r i) (fun k => .edge none (.inl k) (.inl k)))
    (.iffF (.relA i (fun k => .inl k)) (.relB i (fun k => .inl k)))))

def fOp (i : Fin L.nf) : Form L Empty Empty Empty :=
  .allI (.block (L.f i) (.allA (.allB (.imp (.meet (L.f i) (fun k => .edge none (some (.inl k)) (some (.inl k))))
    (.imp (.edge none none none)
      (.iffF (.opA i (fun k => some (.inl k)) none) (.opB i (fun k => some (.inl k)) none)))))))

def fForth : Form L Empty Empty Empty :=
  .allI (.allA (.exI (.exB (.conj (.edge none none none)
    (.allA (.allB (.imp (.edge (some none) none none) (.edge none none none))))))))

def fBack : Form L Empty Empty Empty :=
  .allI (.allB (.exI (.exA (.conj (.edge none none none)
    (.allA (.allB (.imp (.edge (some none) none none) (.edge none none none))))))))

def fAll : Form L Empty Empty Empty :=
  .conj fEq (.conj (.meet L.nr fRel) (.conj (.meet L.nf fOp) (.conj fForth fBack)))

def Good (D : Exp L) : Prop :=
  (∀ s, Atomic D.A D.B (D.edge s)) ∧
  (∀ s a, ∃ t b, D.edge t a b ∧ ∀ a' b', D.edge s a' b' → D.edge t a' b') ∧
  (∀ s b, ∃ t a, D.edge t a b ∧ ∀ a' b', D.edge s a' b' → D.edge t a' b')

lemma holds_of (D : Exp L) (h : Good D) : holds fAll D := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s a a' b b' e e'
    exact (h1 s).1 a b a' b' e e'
  · intro i s x y he
    exact (h1 s).2.1 i x y he
  · intro i s x y a b he hab
    exact (h1 s).2.2 i x y a b he hab
  · intro s a
    exact h2 s a
  · intro s b
    exact h3 s b

lemma good_of (D : Exp L) (h : holds fAll D) : Good D := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun s => ⟨?_, ?_, ?_⟩, fun s a => h4 s a, fun s b => h5 s b⟩
  · intro a b a' b' e e'
    exact h1 s a a' b b' e e'
  · intro i x y he
    exact h2 i s x y he
  · intro i x y a b he hab
    exact h3 i s x y a b he hab

lemma iso_of (D : Exp L) (h : Good D) [Countable D.A.U] [Countable D.B.U] : Iso D.A D.B := by
  classical
  obtain ⟨h1, h2, h3⟩ := h
  have := D.A.inhabited
  have := D.B.inhabited
  have := D.inhabited
  obtain ⟨ea, hea⟩ := exists_surjective_nat D.A.U
  obtain ⟨eb, heb⟩ := exists_surjective_nat D.B.U
  have step : ∀ (n : ℕ) (s : D.I), ∃ t, (∃ b, D.edge t (ea n) b) ∧ (∃ a, D.edge t a (eb n)) ∧
      ∀ a b, D.edge s a b → D.edge t a b := by
    intro n s
    obtain ⟨t, b, ht, hst⟩ := h2 s (ea n)
    obtain ⟨u, a, hu, htu⟩ := h3 t (eb n)
    exact ⟨u, ⟨b, htu _ _ ht⟩, ⟨a, hu⟩, fun a b e => htu _ _ (hst _ _ e)⟩
  choose nxt hA hB hmono using step
  let c : ℕ → D.I := fun n => Nat.rec (Classical.arbitrary D.I) (fun n s => nxt n s) n
  have cs : ∀ n, c (n+1) = nxt n (c n) := fun n => rfl
  have mono : ∀ n m, n ≤ m → ∀ a b, D.edge (c n) a b → D.edge (c m) a b := by
    intro n m hnm
    induction hnm with
    | refl => exact fun _ _ e => e
    | step _ ih => exact fun a b e => by rw [cs]; exact hmono _ _ _ _ (ih a b e)
  let R : D.A.U → D.B.U → Prop := fun a b => ∃ n, D.edge (c n) a b
  have fin : ∀ (k : ℕ) (x : Fin k → D.A.U) (y : Fin k → D.B.U), (∀ j, R (x j) (y j)) →
      ∀ m, ∃ n, m ≤ n ∧ ∀ j, D.edge (c n) (x j) (y j) := by
    intro k x y hxy m
    choose g hg using hxy
    refine ⟨max m (Finset.univ.sup g), le_max_left _ _, fun j => ?_⟩
    exact mono _ _ (le_trans (Finset.le_sup (Finset.mem_univ j)) (le_max_right _ _)) _ _ (hg j)
  have eqv : ∀ a b a' b', R a b → R a' b' → (a = a' ↔ b = b') := by
    rintro a b a' b' ⟨n, hn⟩ ⟨m, hm⟩
    exact (h1 (c (max n m))).1 a b a' b' (mono _ _ (le_max_left _ _) _ _ hn)
      (mono _ _ (le_max_right _ _) _ _ hm)
  have totA : ∀ a, ∃ b, R a b := by
    intro a
    obtain ⟨n, rfl⟩ := hea a
    obtain ⟨b, hb⟩ := hA n (c n)
    exact ⟨b, n+1, hb⟩
  have totB : ∀ b, ∃ a, R a b := by
    intro b
    obtain ⟨n, rfl⟩ := heb b
    obtain ⟨a, ha⟩ := hB n (c n)
    exact ⟨a, n+1, ha⟩
  choose f hf using totA
  choose g hg using totB
  let e : D.A.U ≃ D.B.U :=
    { toFun := f
      invFun := g
      left_inv := fun a => (eqv _ _ _ _ (hg (f a)) (hf a)).2 rfl
      right_inv := fun b => (eqv _ _ _ _ (hf (g b)) (hg b)).1 rfl }
  refine ⟨e, ?_, ?_⟩
  · intro i x
    obtain ⟨n, _, hn⟩ := fin _ x (fun k => f (x k)) (fun k => hf _) 0
    exact (h1 (c n)).2.1 i x _ hn
  · intro i x
    have ha := hf (D.A.op i x)
    obtain ⟨m, hm⟩ := ha
    obtain ⟨n, hmn, hn⟩ := fin _ x (fun k => f (x k)) (fun k => hf _) m
    exact (((h1 (c n)).2.2 i x _ _ _ hn (mono _ _ hmn _ _ hm)).1 rfl).symm

end OMA_H_S

open OMA.S_mo_350778 Cardinal OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_350778.main := by
  intro L K hD A B hEF P hP
  classical
  obtain ⟨play, hc, hch, hat⟩ := hEF
  have : NoMaxOrder Round := Cardinal.noMaxOrder (aleph0_le_aleph _)
  have : Nonempty Round := by
    apply Ordinal.nonempty_toType_iff.2
    exact (Cardinal.ord_eq_zero.not.2 (aleph_pos _).ne')
  have := A.inhabited
  let D : Exp L :=
    { A := A
      B := B
      I := (Round → A.U ⊕ B.U) × Round
      inhabited := ⟨(fun _ => Sum.inl (Classical.arbitrary A.U), Classical.arbitrary Round)⟩
      edge := fun s a b => ∃ j, j ≤ s.2 ∧ play s.1 j = (a, b) }
  have ext : ∀ (s : (Round → A.U ⊕ B.U) × Round) (m : A.U ⊕ B.U),
      ∃ t : (Round → A.U ⊕ B.U) × Round, t.1 t.2 = m ∧
        ∀ a b, D.edge s a b → D.edge t a b := by
    rintro ⟨p, i⟩ m
    obtain ⟨i', hi⟩ := exists_gt i
    refine ⟨(fun j => if j ≤ i then p j else m, i'), if_neg (not_le.2 hi), ?_⟩
    rintro a b ⟨j, hj, e⟩
    refine ⟨j, le_trans hj hi.le, ?_⟩
    rw [← e]
    apply hc
    intro k hk
    exact if_pos (le_trans hk hj)
  have good : Good D := by
    refine ⟨?_, ?_, ?_⟩
    · intro s
      have h := hat s.1
      have sub : ∀ a b, D.edge s a b → ∃ i, play s.1 i = (a, b) := fun a b ⟨j, _, e⟩ => ⟨j, e⟩
      exact ⟨fun a b a' b' x y => h.1 a b a' b' (sub _ _ x) (sub _ _ y),
        fun i x y z => h.2.1 i x y (fun k => sub _ _ (z k)),
        fun i x y a b z w => h.2.2 i x y a b (fun k => sub _ _ (z k)) (sub _ _ w)⟩
    · intro s a
      obtain ⟨t, ht, hst⟩ := ext s (Sum.inl a)
      refine ⟨t, (play t.1 t.2).2, ⟨t.2, le_rfl, ?_⟩, hst⟩
      rcases hch t.1 t.2 with h | h
      · rw [ht] at h
        exact Prod.ext (Sum.inl.inj h).symm rfl
      · rw [ht] at h
        cases h
    · intro s b
      obtain ⟨t, ht, hst⟩ := ext s (Sum.inr b)
      refine ⟨t, (play t.1 t.2).1, ⟨t.2, le_rfl, ?_⟩, hst⟩
      rcases hch t.1 t.2 with h | h
      · rw [ht] at h
        cases h
      · rw [ht] at h
        exact Prod.ext rfl (Sum.inr.inj h).symm
  have key : ∀ Q : Exp L → Prop, K.expanded Q → (∀ E, Q E → Iso E.A E.B → False) → Q D → False := by
    intro Q hQ hno hQD
    obtain ⟨E, ⟨hQE, hE⟩, c1, c2, _⟩ :=
      hD _ (K.andF _ _ hQ (K.firstOrder fAll)) ⟨D, hQD, holds_of D good⟩
    exact hno E hQE (iso_of E (good_of E hE))
  constructor
  · intro ha
    by_contra hb
    exact key _ (K.andF _ _ (K.left P hP) (K.neg _ (K.right P hP)))
      (fun E h iso => h.2 ((K.invariant P hP _ _ iso).1 h.1)) ⟨ha, hb⟩
  · intro hb
    by_contra ha
    exact key _ (K.andF _ _ (K.neg _ (K.left P hP)) (K.right P hP))
      (fun E h iso => h.1 ((K.invariant P hP _ _ iso).2 h.2)) ⟨ha, hb⟩
