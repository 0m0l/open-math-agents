import OMAStatements.S_mo_437949
import Mathlib
namespace OMA.Aux437949
universe u

/-- Neutral plane, with congruence written as equality of lengths. -/
class Geo (X : Type u) where
  B : X → X → X → Prop
  L : Type u
  d : X → X → L
  cm : ∀ a b, d a b = d b a
  ident : ∀ a b c, d a b = d c c → a = b
  seg : ∀ q a b c, ∃ x, B q a x ∧ d a x = d b c
  five : ∀ a b c e a' b' c' e', a ≠ b → B a b c → B a' b' c' →
    d a b = d a' b' → d b c = d b' c' → d a e = d a' e' → d b e = d b' e' → d c e = d c' e'
  bid : ∀ a b, B a b a → a = b
  pasch : ∀ a b c p q, B a p c → B b q c → ∃ x, B p x b ∧ B q x a
  lower : ∃ a b c, ¬ B a b c ∧ ¬ B b c a ∧ ¬ B c a b
  upper : ∀ a b c p q, d a p = d a q → d b p = d b q → d c p = d c q → p ≠ q →
    B a b c ∨ B b c a ∨ B c a b

open Geo
variable {X : Type u} [Geo X]

theorem br (a b : X) : B a b b := by
  obtain ⟨x, h1, h2⟩ := seg a b b b
  have := ident _ _ _ h2; subst this; exact h1

theorem dself (a b : X) : d a a = d b b := by
  obtain ⟨x, h1, h2⟩ := seg a a b b
  have := ident _ _ _ h2; subst this; exact h2

theorem sy {a b c : X} (h : B a b c) : B c b a := by
  obtain ⟨x, h1, h2⟩ := pasch _ _ _ _ _ h (br b c)
  have := bid _ _ h1; subst this; exact h2

theorem bl (a b : X) : B a a b := sy (br b a)

theorem anti {a b c : X} (h : B a b c) (h' : B b a c) : a = b := by
  obtain ⟨x, h1, h2⟩ := pasch _ _ _ _ _ h h'
  have e1 := bid _ _ h1; have e2 := bid _ _ h2; rw [e2, e1]

theorem it {a b c e : X} (h : B a b e) (h' : B b c e) : B a b c := by
  obtain ⟨x, h1, h2⟩ := pasch _ _ _ _ _ h h'
  have e1 := bid _ _ h1; subst e1; exact sy h2

/-- abc, acd gives bcd -/
theorem t361 {a b c e : X} (h : B a b c) (h' : B a c e) : B b c e := sy (it (sy h') (sy h))

theorem add {a b c a' b' c' : X} (h : B a b c) (h' : B a' b' c') (e1 : d a b = d a' b')
    (e2 : d b c = d b' c') : d a c = d a' c' := by
  by_cases e : a = b
  · subst e
    have := ident _ _ _ e1.symm; subst this; exact e2
  · have := five a b c a a' b' c' a' e h h' e1 e2 (dself _ _) (by rw [cm b, cm b', e1])
    rw [cm a, cm a', this]

theorem uniq {q a x y : X} (hq : q ≠ a) (h : B q a x) (h' : B q a y) (e : d a x = d a y) : x = y := by
  have h1 := add h h' rfl e
  have := five q a x x q a x y hq h h rfl rfl h1 e
  exact ident _ _ _ this.symm

theorem ot {a b c e : X} (h : B a b c) (h' : B b c e) (n : b ≠ c) : B a c e := by
  obtain ⟨x, h1, h2⟩ := seg a c c e
  have : x = e := uniq n (t361 h h1) h' h2
  subst this; exact h1

theorem t352 {a b c e : X} (h : B a b e) (h' : B b c e) : B a c e := by
  by_cases n : b = c
  · subst n; exact h
  · exact ot (it h h') h' n

theorem t362 {a b c e : X} (h : B a b c) (h' : B a c e) : B a b e := sy (t352 (sy h') (sy h))

theorem ot2 {a b c e : X} (h : B a b c) (h' : B b c e) (n : b ≠ c) : B a b e := t362 h (ot h h' n)

theorem l317 {a b c a' b' p : X} (h : B a b c) (h' : B a' b' c) (hp : B a p a') :
    ∃ q, B p q c ∧ B b q b' := by
  obtain ⟨x, h1, h2⟩ := pasch _ _ _ _ _ (sy h') hp
  obtain ⟨y, h3, h4⟩ := pasch _ _ _ _ _ (sy h) h1
  exact ⟨y, t352 h2 h4, h3⟩

theorem other (a : X) : ∃ b, a ≠ b := by
  obtain ⟨x, y, z, h, -⟩ := lower (X := X)
  by_cases e : a = x
  · refine ⟨y, fun e2 => h ?_⟩; rw [← e, ← e2]; exact bl _ _
  · exact ⟨x, e⟩

theorem ext (a b : X) : ∃ c, B a b c ∧ b ≠ c := by
  obtain ⟨y, hy⟩ := other b
  obtain ⟨x, h1, h2⟩ := seg a b b y
  refine ⟨x, h1, fun e => hy ?_⟩
  subst e; exact ident _ _ _ h2.symm

theorem l42 {a b c e a' b' c' e' : X} (h : B a b c) (h' : B a' b' c') (e1 : d a c = d a' c')
    (e2 : d b c = d b' c') (e3 : d a e = d a' e') (e4 : d c e = d c' e') : d b e = d b' e' := by
  by_cases n : a = c
  · subst n
    have := bid _ _ h; subst this
    have := ident _ _ _ e1.symm; subst this
    have := bid _ _ h'; subst this; exact e3
  · obtain ⟨x, h1, h2⟩ := ext a c
    obtain ⟨x', h1', h2'⟩ := seg a' c' c x
    have h3 := five _ _ _ _ _ _ _ _ n h1 h1' e1 h2'.symm e3 e4
    exact five x c b e x' c' b' e' h2.symm (sy (t361 h h1)) (sy (t361 h' h1'))
      (by rw [cm x, cm x', h2']) (by rw [cm c, cm c', e2]) h3 e4

theorem l43 {a b c a' b' c' : X} (h : B a b c) (h' : B a' b' c') (e1 : d a c = d a' c')
    (e2 : d b c = d b' c') : d a b = d a' b' := by
  have := l42 (e := a) (e' := a') h h' e1 e2 (dself _ _) (by rw [cm c, cm c', e1])
  rw [cm a, cm a', this]

theorem l45 {a b c a' c' : X} (h : B a b c) (e : d a c = d a' c') :
    ∃ b', B a' b' c' ∧ d a b = d a' b' ∧ d b c = d b' c' := by
  obtain ⟨x, h1, h2⟩ := ext c' a'
  obtain ⟨b', h3, h4⟩ := seg x a' a b
  obtain ⟨c'', h5, h6⟩ := seg x b' b c
  have h7 : B a' b' c'' := t361 h3 h5
  have h8 := add h7 h h4 h6
  have : c'' = c' := uniq h2.symm (t362 h3 h5) (sy h1) (by rw [h8, e])
  subst this
  exact ⟨b', h7, h4.symm, h6.symm⟩

theorem l46 {a b c a' b' c' : X} (h : B a b c) (e1 : d a b = d a' b') (e2 : d b c = d b' c')
    (e3 : d a c = d a' c') : B a' b' c' := by
  obtain ⟨x, h1, h2, h3⟩ := l45 h e3
  have := l42 (e := b) (e' := b') h h1 e3 h3 e1 (by rw [cm c, cm c', e2])
  have := ident _ _ _ this.symm; subst this; exact h1

def Col (a b c : X) : Prop := B a b c ∨ B b c a ∨ B c a b

theorem Col.s1 {a b c : X} (h : Col a b c) : Col b c a := by unfold Col at *; tauto
theorem Col.s2 {a b c : X} (h : Col a b c) : Col b a c := by
  rcases h with h | h | h
  · exact Or.inr (Or.inr (sy h))
  · exact Or.inr (Or.inl (sy h))
  · exact Or.inl (sy h)

theorem colc {a b c a' b' c' : X} (h : Col a b c) (e1 : d a b = d a' b') (e2 : d b c = d b' c')
    (e3 : d a c = d a' c') : Col a' b' c' := by
  rcases h with h | h | h
  · exact Or.inl (l46 h e1 e2 e3)
  · exact Or.inr (Or.inl (l46 h e2 (by rw [cm c, cm c', e3]) (by rw [cm b, cm b', e1])))
  · exact Or.inr (Or.inr (l46 h (by rw [cm c, cm c', e3]) e1 (by rw [cm c, cm c', e2])))

theorem l416 {a b c e a' b' c' e' : X} (n : a ≠ b) (h : Col a b c) (e1 : d a b = d a' b')
    (e2 : d b c = d b' c') (e3 : d a c = d a' c') (e4 : d a e = d a' e') (e5 : d b e = d b' e') :
    d c e = d c' e' := by
  have h' := colc h e1 e2 e3
  rcases h with h | h | h
  · exact five _ _ _ _ _ _ _ _ n h (l46 h e1 e2 e3) e1 e2 e4 e5
  · exact l42 h (l46 h e2 (by rw [cm c, cm c', e3]) (by rw [cm b, cm b', e1]))
      (by rw [cm b, cm b', e1]) (by rw [cm c, cm c', e3]) e5 e4
  · exact five _ _ _ _ _ _ _ _ n.symm (sy h)
      (sy (l46 h (by rw [cm c, cm c', e3]) e1 (by rw [cm c, cm c', e2])))
      (by rw [cm b, cm b', e1]) e3 e5 e4

theorem l417 {a b c p q : X} (n : a ≠ b) (h : Col a b c) (e1 : d a p = d a q) (e2 : d b p = d b q) :
    d c p = d c q := l416 n h rfl rfl rfl e1 e2

theorem l418 {a b c c' : X} (n : a ≠ b) (h : Col a b c) (e1 : d a c = d a c') (e2 : d b c = d b c') :
    c = c' := ident _ _ _ (l417 n h e1 e2).symm

theorem l51 {a b c e : X} (n : a ≠ b) (h1 : B a b c) (h2 : B a b e) : B a c e ∨ B a e c := by
  by_cases hbc : b = c
  · subst hbc; exact Or.inl h2
  by_cases hce : c = e
  · subst hce; exact Or.inl (br _ _)
  obtain ⟨c', hc1, hc2⟩ := seg a e c e
  obtain ⟨e', he1, he2⟩ := seg a c c e
  obtain ⟨b', hb1, hb2⟩ := seg a c' c b
  obtain ⟨b2, hb3, hb4⟩ := seg a e' e b
  have x1 : B b c e' := t361 h1 he1
  have x2 : B b e c' := t361 h2 hc1
  have x3 : B b e' b2 := t361 (t362 h1 he1) hb3
  have x4 : B b c' b' := t361 (t362 h2 hc1) hb1
  have x5 : B c e' b2 := t361 he1 hb3
  have x6 : B e c' b' := t361 hc1 hb1
  have s1 : d b2 c = d b c' := add (sy x5) x2 (by rw [cm b2, hb4, cm]) (by rw [cm e', he2, hc2])
  have x7 : B b c b2 := t362 x1 x3
  have s2 : d b2 b = d b b' := add (sy x7) x4 s1 hb2.symm
  have : b2 = b' := uniq n (t362 (t362 h1 he1) hb3) (t362 (t362 h2 hc1) hb1) (by rw [cm b, s2])
  subst this
  have s3 : d e' c' = d e c := five b c e' c' b2 c' e c hbc x1 (sy x6) (by rw [cm b, ← hb2, cm])
    (by rw [he2, cm c', hc2]) s1.symm (cm _ _)
  obtain ⟨x, hx1, hx2⟩ := pasch _ _ _ _ _ (sy x1) (sy x2)
  have s4 : d x c = d x c' := l42 hx2 hx2 rfl rfl (by grind [cm]) (by grind [cm])
  have s5 : d x e = d x e' := l42 hx1 hx1 rfl rfl (by grind [cm]) (by grind [cm])
  by_cases hcc : c = c'
  · subst hcc; exact Or.inr hc1
  by_cases hxe : e' = x
  · have := ident x e e' (by rw [s5, hxe]); left; rw [← this, ← hxe]; exact he1
  have hce' : c ≠ e' := fun h => hce (ident c e e' (by rw [← he2, ← h]; ))
  obtain ⟨p, hp1, hp2⟩ := seg c' c c e'
  obtain ⟨r, hr1, hr2⟩ := seg e' c c x
  obtain ⟨q, hq1, hq2⟩ := seg p r r p
  have s6 : d r p = d x e' := five e' c r p p c x e' hce'.symm hr1 (it (sy hp1) hx1)
    (by grind [cm]) hr2 (by grind [cm]) hp2
  have s7 : d e c = d q c := five e' x e c p r q c hxe (sy hx2) hq1
    (by grind [cm]) (by grind [cm]) (by grind [cm]) (by grind [cm])
  have hrc : r ≠ c := fun h => by
    subst h
    have := ident _ _ _ hr2.symm; subst this
    exact hcc (ident _ _ _ s4.symm)
  have s8 : d e' p = d e' q := l417 hrc (Or.inl (sy hr1)) (by grind [cm]) (by grind [cm])
  have s9 : d c p = d c q := by grind [cm]
  have s10 : d b p = d b q := l417 hce' (Or.inr (Or.inr x1)) s9 s8
  have s11 : d b2 p = d b2 q := l417 hce' (Or.inl x5) s9 s8
  by_cases hbb : b = b2
  · subst hbb
    have := bid _ _ x4; subst this
    have := bid _ _ x2; subst this; exact Or.inr h1
  have s12 : d c' p = d c' q := l417 hbb (Or.inr (Or.inl (sy x4))) s10 s11
  have s13 : d p p = d p q := l417 hcc (Or.inr (Or.inr (sy hp1) |> fun h => h)) s9 s12
  have := ident _ _ _ s13.symm; subst this
  have := bid _ _ hq1; subst this
  exact absurd (ident _ _ _ s6.symm).symm hxe

theorem l52 {a b c e : X} (n : a ≠ b) (h1 : B a b c) (h2 : B a b e) : B b c e ∨ B b e c := by
  rcases l51 n h1 h2 with h | h
  · exact Or.inl (t361 h1 h)
  · exact Or.inr (t361 h2 h)

theorem l53 {a b c e : X} (h1 : B a b e) (h2 : B a c e) : B a b c ∨ B a c b := by
  obtain ⟨p, hp, n⟩ := ext e a
  exact l52 n.symm (sy (it (sy hp) h1 |> fun h => sy h)) (sy (it (sy hp) h2 |> fun h => sy h))

theorem cr1 (a b : X) : Col a a b := Or.inl (bl _ _)
theorem cr2 (a b : X) : Col a b b := Or.inl (br _ _)
theorem cr3 (a b : X) : Col a b a := (cr1 a b).s1

theorem ct {a b c e : X} (n : a ≠ b) (h1 : Col a b c) (h2 : Col a b e) : Col a c e := by
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
  · rcases l51 n h1 h2 with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (sy h))
  · exact Or.inr (Or.inl (sy (t362 (sy h2) h1)))
  · exact Or.inr (Or.inr (ot2 h2 h1 n))
  · exact Or.inl (t362 (sy h1) h2)
  · rcases l53 (sy h1) (sy h2) with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (sy h))
  · exact Or.inr (Or.inr (it h2 (sy h1)))
  · exact Or.inr (Or.inr (sy (ot2 h1 h2 n)))
  · exact Or.inr (Or.inr (sy (it h1 (sy h2))))
  · rcases l52 n.symm (sy h1) (sy h2) with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (sy h))

theorem c3 {x y a b c : X} (n : x ≠ y) (h1 : Col x y a) (h2 : Col x y b) (h3 : Col x y c) :
    Col a b c := by
  by_cases h : x = a
  · subst h; exact ct n h2 h3
  · exact ct (Ne.symm h) (ct n h1 h2).s2 (ct n h1 h3).s2

theorem inter {a b c e x y : X} (n : ¬ Col a b c) (nab : c ≠ e) (h1 : Col a b x) (h2 : Col a b y)
    (h3 : Col c e x) (h4 : Col c e y) : x = y := by
  by_contra h
  have nn : a ≠ b := fun h => n (h ▸ cr1 _ _)
  have a1 : Col x y a := c3 nn h1 h2 (cr3 _ _)
  have a2 : Col x y b := c3 nn h1 h2 (cr2 _ _)
  have a3 : Col x y c := c3 nab h3 h4 (cr3 _ _)
  exact n (c3 h a1 a2 a3)

theorem Col.s3 {a b c : X} (h : Col a b c) : Col a c b := h.s2.s1
theorem Col.s4 {a b c : X} (h : Col a b c) : Col c a b := h.s1.s1
theorem Col.s5 {a b c : X} (h : Col a b c) : Col c b a := h.s1.s2

theorem bcol {a b c : X} (h : B a b c) : Col a b c := Or.inl h

noncomputable def S (m p : X) : X := Classical.choose (seg p m m p)
theorem Sb (m p : X) : B p m (S m p) := (Classical.choose_spec (seg p m m p)).1
theorem Sd (m p : X) : d m (S m p) = d m p := (Classical.choose_spec (seg p m m p)).2

def Mi (p m q : X) : Prop := B p m q ∧ d p m = d m q

theorem Smi (m p : X) : Mi p m (S m p) := ⟨Sb m p, by rw [cm p, Sd]⟩
theorem Mi.s {p m q : X} (h : Mi p m q) : Mi q m p := ⟨sy h.1, by rw [cm q, ← h.2, cm]⟩
theorem Mi.eq {p m q : X} (h : Mi p m q) : q = S m p := by
  by_cases e : p = m
  · subst e
    have h1 := ident _ _ _ h.2.symm
    have h2 := ident _ _ _ (Sd p p)
    rw [← h1, ← h2]
  · exact uniq e h.1 (Sb m p) (by rw [Sd, ← h.2, cm])
theorem SS (m p : X) : S m (S m p) = p := (Smi m p).s.eq.symm
theorem Smm (m : X) : S m m = m := (ident _ _ _ (Sd m m)).symm
theorem Sinj {m p q : X} (h : S m p = S m q) : p = q := by rw [← SS m p, h, SS]
theorem Scol (m p : X) : Col p m (S m p) := Or.inl (Sb m p)
theorem Sfix {m p : X} (h : S m p = p) : p = m := by
  have := Sb m p; rw [h] at this; exact bid _ _ this

theorem Siso (a p q : X) : d (S a p) (S a q) = d p q := by
  by_cases hp : p = a
  · subst hp; rw [Smm, Sd]
  by_cases hq : q = a
  · subst hq; rw [Smm, cm, Sd, cm]
  have b1 := Sb a p; have b2 := Sb a q; have d1 := Sd a p; have d2 := Sd a q
  have hp' : S a p ≠ a := fun h => hp (by have := SS a p; rw [h, Smm] at this; exact this.symm)
  have hq' : S a q ≠ a := fun h => hq (by have := SS a q; rw [h, Smm] at this; exact this.symm)
  generalize S a p = p' at *
  generalize S a q = q' at *
  obtain ⟨x, x1, x2⟩ := seg p' p q a
  obtain ⟨x', x3, x4⟩ := seg p p' q a
  obtain ⟨y, y1, y2⟩ := seg q' q p a
  obtain ⟨y', y3, y4⟩ := seg q q' p a
  have u1 : B x p a := sy (t361 (sy b1) x1)
  have u2 : B x' p' a := sy (t361 b1 x3)
  have u3 : B y q a := sy (t361 (sy b2) y1)
  have u4 : B y' q' a := sy (t361 b2 y3)
  have v0 : d x a = d a y := add u1 (sy u3) (by grind [cm]) (by grind [cm])
  have v1 : d x a = d x' a := add u1 u2 (by grind [cm]) (by grind [cm])
  have v2 : d y a = d y' a := add u3 u4 (by grind [cm]) (by grind [cm])
  have w0 : B x a x' := by
    exact ot2 (ot u1 b1 hp) (sy u2) hp'.symm
  have w1 : B y a y' := by
    exact ot2 (ot u3 b2 hq) (sy u4) hq'.symm
  have hxa : x ≠ a := fun h => by subst h; exact hp ((bid _ _ u1)).symm
  have k1 : d x' y' = d y x := five x a x' y' y' a y x hxa w0 (sy w1) (by grind [cm]) (by grind [cm])
    (by grind [cm]) (by grind [cm])
  have k2 : d q x = d q' x' := l42 u3 u4 (by grind [cm]) (by grind [cm]) (by grind [cm]) (by grind [cm])
  have k3 : d p q = d p' q' := l42 u1 u2 (by grind [cm]) (by grind [cm]) (by grind [cm]) (by grind [cm])
  exact k3.symm

theorem SB {a b c : X} (m : X) (h : B a b c) : B (S m a) (S m b) (S m c) :=
  l46 h (Siso _ _ _).symm (Siso _ _ _).symm (Siso _ _ _).symm
theorem SMi {a b c : X} (m : X) (h : Mi a b c) : Mi (S m a) (S m b) (S m c) :=
  ⟨SB m h.1, by rw [Siso, Siso, h.2]⟩

theorem Muniq {p q x y : X} (h1 : Mi p x q) (h2 : Mi p y q) : x = y := by
  have e1 := h1.eq; have e2 := h2.eq
  have a0 := Siso x p y
  have a1 := Siso x q y
  have e3 := h1.s.eq
  rw [← e1] at a0; rw [← e3] at a1
  have hp := h2.2
  have hB : B p (S x y) q := by
    have := SB x (sy h2.1); rwa [← e1, ← e3] at this
  have hne : S x y = y := by
    by_cases n : p = q
    · subst n; rw [← bid _ _ hB, ← bid _ _ h2.1]
    · exact (l418 n (Col.s3 (Or.inl hB)) (by grind [cm]) (by grind [cm]))
  exact (Sfix hne).symm

theorem bac {m a b : X} (h : B m b a) (e : d m a = d m b) : a = b := by
  obtain ⟨p, hp, n⟩ := ext a m
  exact uniq n.symm (sy hp) (sy (t361 (sy h) hp)) e

theorem l720 {a m b : X} (h : Col a m b) (e : d a m = d m b) : a = b ∨ Mi a m b := by
  rcases h with h | h | h
  · exact Or.inr ⟨h, e⟩
  · exact Or.inl (bac h (by grind [cm]))
  · exact Or.inl (bac (sy h) (by grind [cm])).symm

theorem l721 {a b c e p : X} (n : ¬ Col a b c) (nbe : b ≠ e) (e1 : d a b = d c e) (e2 : d b c = d e a)
    (h1 : Col a p c) (h2 : Col b p e) : Mi a p c ∧ Mi b p e := by
  -- p' is the image of p under b e -> e b
  have ⟨p', k1, k2, k3⟩ : ∃ p', d b p = d e p' ∧ d e p = d b p' ∧ Col b p' e := by
    rcases h2 with h | h | h
    · obtain ⟨r, r1, r2, r3⟩ := l45 h (cm b e)
      exact ⟨r, r2, by grind [cm], Col.s5 (Or.inl r1)⟩
    · obtain ⟨r, r1, r2⟩ := seg e b e p
      refine ⟨r, ?_, r2.symm, by grind [→ bcol, → Col.s1, → Col.s2]⟩
      have := add (sy h |> fun h => h) r1 (cm b e) r2.symm
      exact this
    · obtain ⟨r, r1, r2⟩ := seg b e b p
      refine ⟨r, r2.symm, ?_, Col.s3 (Or.inl r1)⟩
      exact add h r1 (cm e b) r2.symm
  have m1 : d p a = d p' c := l416 (a' := e) (b' := b) (c' := p') nbe h2.s3 (cm _ _) k2 k1 (by grind [cm]) (by grind [cm])
  have m2 : d p c = d p' a := l416 (a' := e) (b' := b) (c' := p') nbe h2.s3 (cm _ _) k2 k1 (by grind [cm]) (by grind [cm])
  have m3 : Col c p' a := colc h1 (by grind [cm]) (by grind [cm]) (cm _ _)
  have nac : a ≠ c := fun h => n (h ▸ cr3 _ _)
  have : p = p' := inter (a := a) (b := c) (c := b) (e := e) (fun h => n h.s3) nbe h1.s3 (by grind [→ bcol, → Col.s1, → Col.s2]) h2.s3 k3.s3
  subst this
  constructor
  · rcases l720 h1 (by grind [cm]) with h | h
    · exact absurd h nac
    · exact h
  · rcases l720 h2 (by grind [cm]) with h | h
    · exact absurd h nbe
    · exact h

/-- isosceles triangles have midpoints of the base -/
theorem l725 {a b c : X} (e : d c a = d c b) : ∃ x, Mi a x b := by
  by_cases hab : a = b
  · subst hab; exact ⟨a, bl _ _, rfl⟩
  by_cases hc : Col a c b
  · rcases l720 hc (by grind [cm]) with h | h
    · exact absurd h hab
    · exact ⟨_, h⟩
  have hca : c ≠ a := fun h => hc (h ▸ cr1 _ _)
  have hcb : c ≠ b := fun h => hc (h ▸ cr2 _ _)
  obtain ⟨p, p1, p2⟩ := ext c a
  obtain ⟨q, q1, q2⟩ := seg c b a p
  obtain ⟨r, r1, r2⟩ := pasch _ _ _ _ _ (sy p1) (sy q1)
  obtain ⟨x, x1, x2⟩ := pasch _ _ _ _ _ p1 r2
  have s1 : d p b = d q a := five c a p b c b q a hca p1 q1 e q2.symm e.symm (cm _ _)
  obtain ⟨r', t1, t2, t3⟩ := l45 r1 (show d a q = d b p by grind [cm])
  have u1 : d r b = d r' a := l42 r1 t1 (by grind [cm]) t3 (cm _ _) (by grind [cm])
  have u2 : d r p = d r' q := l42 r1 t1 (by grind [cm]) t3 (by grind [cm]) (cm _ _)
  have t4 : B a r' q := l46 r2 (by grind [cm]) u2 (by grind [cm])
  have hbq : b ≠ q := fun h => p2 (ident _ _ _ (by rw [← q2, h]))
  have haq : a ≠ q := fun h => hc (by rw [h]; exact (bcol q1).s1.s1.s1.s4.s4.s1.s2.s1.s1.s1.s4 |> fun k => by grind [→ bcol, → Col.s1, → Col.s2])
  have hbp : b ≠ p := fun h => hc (by rw [h]; have := bcol p1; grind [→ bcol, → Col.s1, → Col.s2])
  have hrr : r = r' := by
    refine inter (a := a) (b := q) (c := b) (e := p) ?_ hbp (Col.s3 (Or.inl r1)) (Col.s3 (Or.inl t4)) (Col.s3 (Or.inl r2)) (Col.s3 (Or.inl t1))
    intro h
    exact hc (c3 hbq (a := a) (b := c) (c := b) (by grind [→ bcol, → Col.s1, → Col.s2]) (by grind [→ bcol, → Col.s1, → Col.s2]) (cr3 _ _))
  subst hrr
  have hcr : c ≠ r := fun h => by
    subst h
    have hcq : c ≠ q := fun h => by subst h; exact hcb (bid _ _ q1)
    exact hc (c3 hcq (by grind [→ bcol, → Col.s1, → Col.s2]) (cr3 _ _) (by grind [→ bcol, → Col.s1, → Col.s2]))
  have v : d x a = d x b := l417 hcr (by grind [→ bcol, → Col.s1, → Col.s2]) e (by grind [cm])
  exact ⟨x, x1, by grind [cm]⟩

theorem krip_core {a1 a2 b1 b2 c m1 m2 : X} (_ha : B a1 c a2) (hb : B b1 c b2) (e1 : d c a1 = d c b1)
    (e2 : d c a2 = d c b2) (h1 : Mi a1 m1 b1) (h2 : Mi a2 m2 b2) (n : b2 ≠ c)
    (hl : B c a1 (S c a2)) : B m1 c m2 := by
  have e3 : d c (S c a2) = d c (S c b2) := by rw [Sd, Sd, e2]
  have hm := SMi c h2
  have hb' : B c b1 (S c b2) := by
    obtain ⟨y, y1, y2, y3⟩ := l45 hl e3
    have : b1 = y := uniq n (sy hb) (it (sy (sy (Sb c b2)) |> fun h => h) y1 |> fun h => h) (by rw [← e1, y2])
    subst this; exact y1
  have hcm := Sb c m2
  generalize S c a2 = a at *
  generalize S c b2 = b at *
  generalize S c m2 = m at *
  obtain ⟨q, q1, q2⟩ := l317 (sy hl) (sy hb') hm.1
  have k1 : d a a1 = d b b1 := l43 (sy hl) (sy hb') (by grind [cm]) (by grind [cm])
  have hm2 := hm.2
  have k2 : d a1 m = d b1 m := l42 hl hb' e3 (by grind [cm]) rfl (by grind [cm])
  have k3 : d q a1 = d q b1 := by
    by_cases h : c = m
    · subst h; rw [← bid _ _ q1]; exact e1
    · exact l417 h (by grind [→ bcol, → Col.s1, → Col.s2]) e1 (by grind [cm])
  have : m1 = q := Muniq h1 ⟨q2, by grind [cm]⟩
  subst this
  exact t361 q1 (sy hcm)

theorem krippen {a1 a2 b1 b2 c m1 m2 : X} (ha : B a1 c a2) (hb : B b1 c b2) (e1 : d c a1 = d c b1)
    (e2 : d c a2 = d c b2) (h1 : Mi a1 m1 b1) (h2 : Mi a2 m2 b2) : B m1 c m2 := by
  by_cases n2 : b2 = c
  · subst n2
    have := ident _ _ _ e2; subst this
    rw [← bid _ _ h2.1]; exact br _ _
  by_cases n1 : b1 = c
  · subst n1
    have := ident _ _ _ e1; subst this
    rw [← bid _ _ h1.1]; exact bl _ _
  have na2 : a2 ≠ c := fun h => n2 (by rw [h] at e2; exact (ident _ _ _ e2.symm).symm)
  rcases l52 na2 (sy ha) (Sb c a2) with h | h
  · exact krip_core ha hb e1 e2 h1 h2 n2 h
  · have := SB c h
    rw [Smm, SS] at this
    exact sy (krip_core (sy ha) (sy hb) e2 e1 h2 h1 n1 this)

def Per (a b c : X) : Prop := d a c = d a (S b c)

theorem Per.s {a b c : X} (h : Per a b c) : Per c b a := by
  unfold Per at *
  have := Siso b a (S b c)
  rw [SS] at this
  rw [cm c, h, ← this, cm]

theorem l87 {a b c : X} (h1 : Per a b c) (h2 : Per a c b) : b = c := by
  by_contra n
  have h3 := h2.s
  unfold Per at h1 h3
  have k0 := Sd c a
  have k : d (S b c) a = d (S b c) (S c a) :=
    l417 n (bcol (Sb b c)).s2 h3 k0.symm
  by_cases ha : a = S c a
  · have := Sfix ha.symm; subst this
    have := ident _ _ _ h1.symm
    exact n (Sfix this.symm).symm
  · have := l417 (c := c) ha (by grind [→ bcol, → Col.s1, → Col.s2, Sb]) h1 (by grind [cm])
    have := ident _ _ _ this.symm
    exact n (Sfix this.symm).symm

theorem per_col {a b c w : X} (h : Per a b c) (n : a ≠ b) (hc : Col a b w) : Per w b c :=
  l417 n hc h (by rw [Sd])

theorem per_col' {a b c w : X} (h : Per a b c) (n : c ≠ b) (hc : Col c b w) : Per a b w :=
  (per_col h.s n hc).s

theorem l89 {a b c : X} (h : Per a b c) (hc : Col a b c) : a = b ∨ c = b := by
  by_cases n : a = b
  · exact Or.inl n
  · have := ident _ _ _ (per_col h n hc).symm
    exact Or.inr (Sfix this.symm)

theorem foot {a b c : X} (h : ¬ Col a b c) : ∃ x, Col a b x ∧ Per a x c ∧ Per b x c := by
  have nab : a ≠ b := fun e => h (e ▸ cr1 _ _)
  have nac : a ≠ c := fun e => h (e ▸ cr3 _ _)
  obtain ⟨y, y1, y2⟩ := seg b a a c
  have nay : a ≠ y := fun e => nac (ident _ _ _ (by rw [← y2, e]))
  have hy := bcol y1
  obtain ⟨p, hp⟩ := l725 (c := a) (a := c) (b := y) y2.symm
  have nyc : c ≠ y := fun e => h (by rw [e]; grind [→ Col.s1, → Col.s2])
  have npy : p ≠ y := fun e => by subst e; exact nyc (ident _ _ _ hp.2)
  have npc : p ≠ c := fun e => by subst e; exact nyc (ident _ _ _ hp.2.symm)
  obtain ⟨z, z1, z2⟩ := seg a y y p
  obtain ⟨q, q1, q2⟩ := seg p y y a
  have nyz : y ≠ z := fun e => npy (ident _ _ _ (by rw [cm, ← z2, e]))
  have nyq : y ≠ q := fun e => nay (ident _ _ _ (by rw [cm, ← q2, e]))
  obtain ⟨c', c1, c2⟩ := seg (S z q) y y c
  have s1 : d z q = d p a := five a y z q q y p a nay z1 (sy q1) (by grind [cm]) (by grind [cm]) (cm _ _) (by grind [cm])
  have npa : p ≠ a := fun e => by
    subst e
    have := bcol hp.1
    exact h (c3 nay (by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3]) (by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3]) (by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3]))
  have e1 := Siso p a c
  rw [← hp.eq] at e1
  have s2 : d (S p a) y = d (S z q) y := five a p (S p a) y q z (S z q) y npa.symm (Sb _ _) (Sb _ _)
    (by grind [cm]) (by grind [cm, Sd]) (by grind [cm]) (by grind [cm])
  obtain ⟨x, hx⟩ := l725 (c := y) (a := c) (b := c') c2.symm
  have hcyq : B c y q := ot hp.1 q1 npy
  have hB := krippen hcyq (sy c1) c2.symm (by grind [cm]) hx (Smi z q)
  have ca : Col y z a := by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3]
  have cb : Col y z b := c3 nay (by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3]) (by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3]) (by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3])
  have cx : Col y z x := by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3]
  have cab : Col a b x := c3 nyz ca cb cx
  have hP : Per y x c := by unfold Per; rw [← hx.eq]; exact c2.symm
  have nxy : y ≠ x := fun e => by
    subst e
    have nyc' : y ≠ c' := fun e => nyc (ident _ _ _ (by rw [← e] at c2; rw [cm, ← c2]))
    have i1 : Col y c q := by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3]
    have i2 : Col y c c' := by have := bcol hx.1; grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3]
    have i3 : Col y c (S z q) := c3 (x := y) (y := c') nyc' (by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3]) (by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3]) (by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3])
    have nq : q ≠ S z q := fun e => by
      have := Sfix e.symm
      subst this
      exact npa (ident _ _ _ s1.symm)
    have i4 : Col y c z := c3 (x := q) (y := S z q) nq (c3 nyc.symm (by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3]) (by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3]) (by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3])) (c3 nyc.symm (by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3]) (by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3]) (by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3])) (by have := Scol z q; grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3])
    exact h (c3 nyz ca cb (by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3]))
  have key : ∀ w, Col a b w → Per w x c := fun w hw =>
    per_col hP nxy (c3 nab (c3 nyz ca cb (by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3]) |> fun k => k) cab hw)
  exact ⟨x, cab, key a (cr3 _ _), key b (cr2 _ _)⟩

/-- a perpendicular at `a`, on the other side from `c` -/
theorem erect {a b c : X} (h : ¬ Col a b c) : ∃ p t, Per b a p ∧ p ≠ a ∧ Col a b t ∧ B c t p := by
  have nab : a ≠ b := fun e => h (e ▸ cr1 _ _)
  have nac : a ≠ c := fun e => h (e ▸ cr3 _ _)
  obtain ⟨x, hx, p1, p2⟩ := foot h
  by_cases e : x = a
  · subst e
    refine ⟨S x c, x, ?_, ?_, cr3 _ _, Sb _ _⟩
    · unfold Per at *; rw [SS, p2]
    · intro e; exact nac (by have := SS x c; rw [e, Smm] at this; exact this)
  have nxc : x ≠ c := fun e => h (e ▸ hx)
  unfold Per at p1
  obtain ⟨p, hp⟩ := l725 (c := a) (a := S x c) (b := S a c) (by rw [← p1, Sd])
  obtain ⟨t, t1, t2⟩ := l317 (sy (Sb x c)) (sy (Sb a c)) hp.1
  have npa : p ≠ a := fun e => by
    subst e
    have := hp.eq
    have := Sinj this
    exact nxc (Sfix this.symm).symm
  have hper : Per x a p := by
    unfold Per
    have g := SMi a hp
    rw [SS] at g
    have g1 := hp.2
    have g2 := g.2
    have i0 := Siso a (S x c) p
    have i1 := Siso a (S a c) (S x c)
    have i2 := Siso a (S a c) x
    have i3 := Siso a (S x c) (S a x)
    have i4 := Siso a x p
    rw [SS] at i1 i2 i3
    have i5 : Per (S a x) x c := per_col p1 (Ne.symm e) (by have := Scol a x; grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3])
    unfold Per at i5
    have i6 := Sd x c
    have : d p x = d (S a p) x := l42 (sy hp.1) g.1 (by grind [cm]) (by grind [cm]) (by grind [cm]) (by grind [cm])
    rw [cm x p, this, cm]
  exact ⟨p, t, per_col hper e (by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3]), npa, c3 e (by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3]) (by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3]) (by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3]), sy t1⟩

theorem l824 {a b p q t : X} (hab : a ≠ b) (hq : Per a b q) (hqb : q ≠ b) (hp : Per b a p) (hpa : p ≠ a)
    (ht : Col a b t) (hb : B q t p) {r : X} (hr : B b r q) (hl : d b r = d a p) : ∃ x, Mi a x b := by
  have hrb : r ≠ b := fun e => hpa (by subst e; exact (ident _ _ _ hl.symm).symm)
  obtain ⟨x, x1, x2⟩ := pasch _ _ _ _ _ (sy hb) hr
  have hxc : Col a b x := by
    by_cases e : t = b
    · subst e; have := bid _ _ x1; rw [← this]; exact cr2 _ _
    · exact c3 e (by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3]) (by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3]) (by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3])
  have prb : Per a b r := per_col' hq hqb (by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3])
  have prb' : Per r b a := prb.s
  have nxa : x ≠ a := fun e => by
    subst e
    have := (per_col' hp hpa (w := r) (by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3])).s
    exact hab (l87 this prb')
  have nxb : x ≠ b := fun e => by
    subst e
    have : Per a x p := per_col' prb hrb (by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3])
    exact hab (l87 hp.s this.s)
  have nbr : ¬ Col a b r := fun k => by
    rcases l89 prb k with k | k
    · exact hab k
    · exact hrb k
  have nap : ¬ Col a b p := fun k => by
    rcases l89 hp k.s2 with k | k
    · exact hab k.symm
    · exact hpa k
  have hxp : Per x a p := per_col hp hab.symm hxc.s2
  unfold Per at hxp
  obtain ⟨r', r1, r2⟩ := seg (S a p) x x r
  obtain ⟨m, hm⟩ := l725 (c := x) (a := r) (b := r') r2.symm
  have hk := krippen x2 (sy r1) r2.symm hxp hm (Smi a p)
  have pxm : Per x m r := by unfold Per; rw [← hm.eq]; exact r2.symm
  have nxm : x ≠ m := fun e => by
    subst e
    have npp : p ≠ S a p := fun e => hpa (Sfix e.symm)
    have nxr : x ≠ r := fun e => nbr (e ▸ hxc)
    have nxr' : x ≠ r' := fun e => nxr (ident _ _ _ (by rw [← r2, e]) |> fun k => k)
    have o1 : Col x r r' := by have := bcol hm.1; grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3]
    have o2 : Col x r p := by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3]
    have o3 : Col x r (S a p) := c3 (x := x) (y := r') nxr' (by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3]) (by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3]) (by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3])
    have o4 : Col x r a := c3 (x := p) (y := S a p) npp (c3 nxr (by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3]) (by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3]) (by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3])) (c3 nxr (by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3]) (by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3]) (by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3])) (by have := Scol a p; grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3])
    exact nbr (c3 nxa (by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3]) (by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3]) (by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3]))
  have hmb : m = b := by
    by_contra hne
    have q1 : Per m b r := per_col prb hab (c3 nxa (by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3]) (by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3]) (by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3]))
    have q2 : Per b m r := per_col pxm nxm (c3 nxa (by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3]) (by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3]) (by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3]))
    exact hne (l87 q1.s q2.s).symm
  subst hmb
  have w0 := Sd a p
  have w1 := hm.2
  have npx : p ≠ x := fun e => nap (e ▸ hxc)
  have w2 : d r (S a p) = d r' p := five p x r (S a p) (S a p) x r' p npx (sy x2) r1 (by grind [cm]) r2.symm (cm _ _) hxp.symm
  have w3 : d p (S a p) = d r r' := add (Sb a p) hm.1 (by grind [cm]) (by grind [cm])
  have w4 : d a r = d m p := l42 (Sb a p) hm.1 w3 (by grind [cm]) (cm _ _) (by grind [cm])
  exact ⟨x, (l721 (a := a) (b := p) (c := m) (e := r) (p := x) (fun k => nap k.s3)
    (fun e => npx (by subst e; exact bid _ _ x2)) (by grind [cm]) (by grind [cm]) hxc.s3 (by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3])).1⟩

theorem letot (a b c e : X) : (∃ r, B c r e ∧ d c r = d a b) ∨ (∃ r, B a r b ∧ d a r = d c e) := by
  obtain ⟨f, f1, f2⟩ := ext e c
  obtain ⟨x, x1, x2⟩ := seg f c a b
  rcases l52 f2.symm x1 (sy f1) with h | h
  · exact Or.inl ⟨x, h, x2⟩
  · obtain ⟨r, r1, r2, -⟩ := l45 h x2
    exact Or.inr ⟨r, r1, r2.symm⟩

theorem mid (a b : X) : ∃ x, Mi a x b := by
  by_cases hab : a = b
  · subst hab; exact ⟨a, bl _ _, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, ¬ Col a b c := by
    by_contra k
    push Not at k
    obtain ⟨u, v, w, h1, h2, h3⟩ := lower (X := X)
    rcases c3 hab (k u) (k v) (k w) with h | h | h <;> contradiction
  obtain ⟨q, t0, q1, q2, -, -⟩ := erect (fun h : Col b a c => hc h.s2)
  have hq : ¬ Col a b q := fun k => by
    rcases l89 q1 k with k | k
    · exact hab k
    · exact q2 k
  obtain ⟨p, t, p1, p2, t1, t2⟩ := erect hq
  rcases letot a p b q with ⟨r, r1, r2⟩ | ⟨r, r1, r2⟩
  · exact l824 hab q1 q2 p1 p2 t1 t2 r1 r2
  · obtain ⟨x, hx⟩ := l824 (Ne.symm hab) p1 p2 q1 q2 t1.s2 (sy t2) r1 r2
    exact ⟨x, hx.s⟩

theorem dbl {b y y' x x' : X} (h : B b y y') (h1 : Mi b y x) (h2 : Mi b y' x') : B b x x' := by
  by_cases n : b = y
  · subst n
    rw [← ident _ _ _ h1.2.symm]; exact bl _ _
  have g := SB y' h
  rw [Smm, ← h2.eq] at g
  have e0 := Siso y' b y
  rw [← h2.eq] at e0
  have k1 : B y y' x' := t361 h h2.1
  have k2 : B x' (S y' y) y := t362 g (sy k1)
  obtain ⟨v, v1, v2, v3⟩ := l45 k2 (cm x' y)
  have k3 : B b y x' := t362 h h2.1
  have : v = x := uniq n (it k3 v1) h1.1 (by rw [← v2, e0, h1.2])
  subst this
  exact t352 k3 v1

theorem hlv {b y y' x x' : X} (h : B b x x') (h1 : Mi b y x) (h2 : Mi b y' x') : B b y y' := by
  rcases l53 (t362 h1.1 h) h2.1 with k | k
  · exact k
  · have := dbl k h2 h1
    have : x = x' := anti (sy this) (sy h)
    subst this
    rw [Muniq h1 h2]; exact br _ _

theorem half {a m b a' m' b' : X} (h1 : Mi a m b) (h2 : Mi a' m' b') (e : d a b = d a' b') :
    d a m = d a' m' := by
  obtain ⟨v, v1, v2, v3⟩ := l45 h1.1 e
  have : v = m' := Muniq ⟨v1, by rw [← v2, h1.2, v3]⟩ h2
  subst this; exact v2

theorem triB {p x y b : X} (h1 : Mi p x y) (h2 : Mi x y b) : B p x b := by
  by_cases n : x = y
  · subst n; rw [ident _ _ _ h1.2]; exact bl _ _
  · exact ot2 h1.1 h2.1 n

theorem tri_core {p x y x' y' b : X} (h1 : Mi p x y) (h2 : Mi x y b) (h3 : Mi p x' y')
    (h4 : Mi x' y' b) (h : B p x x') : x = x' := by
  have b1 := triB h1 h2
  have b2 := triB h3 h4
  have a1 := h1.2; have a2 := h2.2; have a3 := h3.2; have a4 := h4.2
  obtain ⟨v, v1, v2, v3⟩ := l45 h (show d p x' = d b y' by grind [cm])
  have c1 : B b y p := t362 h2.s.1 (sy b1)
  have c2 : B b v p := t362 v1 (t362 h4.s.1 (sy b2))
  have e : d b y = d b v := by grind [cm]
  have : v = y := by
    rcases l53 c1 c2 with k | k
    · exact bac k e.symm
    · exact (bac k e).symm
  subst this
  exact anti (t361 h b2) (sy (dbl v1 h2.s h4.s))

theorem tri_uniq {p x y x' y' b : X} (h1 : Mi p x y) (h2 : Mi x y b) (h3 : Mi p x' y')
    (h4 : Mi x' y' b) : x = x' := by
  rcases l53 (triB h1 h2) (triB h3 h4) with h | h
  · exact tri_core h1 h2 h3 h4 h
  · exact (tri_core h3 h4 h1 h2 h).symm

theorem mc1 {a b c x y z : X} (h : B a b c) (h1 : Mi a x b) (h2 : Mi b y c) (h3 : Mi c z a) :
    d x y = d a z := by
  by_cases n : a = x
  · subst n
    have := ident _ _ _ h1.2.symm; subst this
    rw [Muniq h2 h3.s]
  have a1 : B x b c := t361 h1.1 h
  have a2 : B x b y := it a1 h2.1
  have a3 : B x y c := t352 a1 h2.1
  obtain ⟨w, w1, w2, w3⟩ := l45 (sy a3) (cm c x)
  have a4 : B a x c := t362 h1.1 h
  have e1 := h1.2; have e2 := h2.2
  have e : d a w = d x y := add (it a4 w1) a2 h1.2 (by grind [cm])
  have : w = z := Muniq ⟨t352 a4 w1, by grind [cm]⟩ h3.s
  subst this; exact e.symm

theorem mc2 {a b c x y z : X} (h : B a c b) (h1 : Mi a x b) (h2 : Mi b y c) (h3 : Mi c z a) :
    d x y = d a z := by
  have e := mc1 h h3.s h2.s h1.s
  have k := hlv (sy h) h2 h1.s
  have k1 : B y x a := t361 k (sy h1.1)
  have k2 : B a z y := t362 h3.s.1 (it h (sy h2.1))
  rw [cm x y]
  exact l43 k1 k2 (cm _ _) (by rw [e, cm])

theorem mcol {a b c x y z : X} (h : Col a b c) (h1 : Mi a x b) (h2 : Mi b y c) (h3 : Mi c z a) :
    d x y = d a z := by
  rcases h with h | h | h
  · exact mc1 h h1 h2 h3
  · exact mc2 (sy h) h1 h2 h3
  · have := mc2 h h2.s h1.s h3.s
    rw [cm x, this, h3.2, cm]

def GML (X : Type u) [Geo X] : Prop := ∀ a b c x y z : X, Mi a x b → Mi b y c → Mi c z a → d x y = d a z
def GCE (X : Type u) [Geo X] : Prop := ∀ a b c : X, ∃ p q x y, Mi a p c ∧ Mi b q c ∧ B a x q ∧ Mi p x y ∧ Mi x y b

theorem ml_of_ce (H : GCE X) : GML X := by
  intro a b c x y z h1 h2 h3
  by_cases hc : Col a b c
  · exact mcol hc h1 h2 h3
  have nab : a ≠ b := fun e => hc (e ▸ cr1 _ _)
  obtain ⟨p, hp⟩ := mid a x
  obtain ⟨M, hM⟩ := mid x b
  have e1 : d p x = d x M := by rw [← hp.2]; exact half hp hM h1.2
  have m1 : Mi p x M := ⟨it (t361 hp.1 h1.1) hM.1, e1⟩
  have hA : Mi (S p c) p c := (Smi p c).s
  have hAp : p ≠ S p c := fun e => by
    have := Sinj (m := p) (p := p) (q := c) (by rw [Smm]; exact e)
    subst this
    exact hc (by have := bcol (t362 hp.1 h1.1); grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3])
  have npb : p ≠ b := fun e => by
    subst e
    have := anti (sy h1.1 |> fun k => sy k |> sy) (sy hp.1)
    subst this
    exact nab (ident _ _ _ h1.2)
  have nA : ¬ Col b p (S p c) := fun k => by
    have k1 : Col b p c := c3 hAp (by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3]) (by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3]) (by have := Scol p c; grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3])
    have k2 := bcol (t362 hp.1 h1.1)
    exact hc (c3 npb.symm (by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3]) (by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3]) k1)
  obtain ⟨p0, q0, x0, y0, g1, g2, g3, g4, g5⟩ := H (S p c) b c
  obtain rfl := Muniq g1 hA
  obtain rfl := Muniq g2 h2
  obtain rfl := tri_uniq g4 g5 m1 hM
  obtain ⟨p1, q1, x1, y1, i1, i2, i3, i4, i5⟩ := H b (S p0 c) c
  obtain rfl := Muniq i1 h2
  obtain rfl := Muniq i2 hA
  have b1 := triB i4 i5
  have b0 := triB g4 g5
  have : x1 = x0 := inter (fun k => nA k) (c := S q1 c) (e := p1) (a := b) (b := q1) (fun e => nA (by rw [← e] at g3; rw [← bid _ _ g3] at b0; grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3])) (by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3]) (by have := triB g4 g5; grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3]) (by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3]) (by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3])
  subst this
  have f := SMi q1 i5
  rw [SS, ← hp.s.eq] at f
  have f2 := Muniq f h3.s
  rw [cm, i4.2, ← Siso q1, f2, ← hp.s.eq]

theorem ce_nd (H : GML X) {a b c : X} (hc : ¬ Col a b c) :
    ∃ p q x y, Mi a p c ∧ Mi b q c ∧ B a x q ∧ Mi p x y ∧ Mi x y b := by
  obtain ⟨p, hp⟩ := mid a c
  obtain ⟨q, hq⟩ := mid b c
  obtain ⟨x, x1, x2⟩ := pasch _ _ _ _ _ hp.1 hq.1
  obtain ⟨y, hy⟩ := mid x b
  obtain ⟨n, hn⟩ := mid x a
  obtain ⟨m, hm⟩ := mid a b
  obtain ⟨k, hk⟩ := mid c x
  have e1 := H _ _ _ _ _ _ hq hp.s hm
  have e2 := H _ _ _ _ _ _ hy.s hn hm
  have e3 := H _ _ _ _ _ _ hy hq hk
  have e4 := H _ _ _ _ _ _ hn hp hk
  have b1 : B p x y := it x1 hy.1
  have b2 : B q x n := it x2 hn.1
  have npb : p ≠ b := fun e => hc (by have := bcol hp.1; subst e; exact this)
  have nqb : q ≠ b := fun e => hc (by
    subst e; rw [ident _ _ _ hq.2.symm] ; exact cr2 _ _)
  have nac : a ≠ c := fun e => hc (e ▸ cr3 _ _)
  have npc : p ≠ c := fun e => by subst e; exact nac (ident _ _ _ hp.2)
  have hpbq : ¬ Col p b q := fun h => by
    have k1 : Col p b c := c3 nqb (by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3]) (by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3]) (by have := bcol hq.1; grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3])
    have := bcol hp.1
    exact hc (c3 npc (by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3]) (by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3]) (by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3]))
  have hpqy : ¬ Col p q y := fun h => by
    by_cases e : y = p
    · subst e
      have := bid _ _ b1; subst this
      exact npb (ident _ _ _ hy.2.symm)
    · have : Col y p b := by
        have := bcol (t352 x1 hy.1); grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3]
      exact hpbq (c3 (Ne.symm e) (by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3]) (by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3]) (by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3]))
  have nqn : q ≠ n := fun e => by
    subst e
    have := bid _ _ b2; subst this
    have := ident _ _ _ hn.2.symm; subst this
    exact hc (by have := bcol hq.1; grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3])
  have := (l721 (a := p) (b := q) (c := y) (e := n) (p := x) hpqy nqn (by grind [cm]) (by grind [cm]) (by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3]) (by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3])).1
  exact ⟨p, q, x, y, hp, hq, sy x2, this, hy⟩

theorem ce_of_ml (H : GML X) : GCE X := by
  intro a b c
  by_cases hc : Col a b c
  swap
  · exact ce_nd H hc
  obtain ⟨p, hp⟩ := mid a c
  obtain ⟨q, hq⟩ := mid b c
  by_cases hbp : b = p
  · subst hbp
    exact ⟨b, q, b, b, hp, hq, it hp.1 hq.1, ⟨bl _ _, rfl⟩, ⟨bl _ _, rfl⟩⟩
  obtain ⟨A, hA⟩ : ∃ A, ¬ Col b p A := by
    by_contra k
    push Not at k
    obtain ⟨u, v, w, h1, h2, h3⟩ := lower (X := X)
    rcases c3 hbp (k u) (k v) (k w) with h | h | h <;> contradiction
  have npA : p ≠ A := fun e => hA (e ▸ cr2 _ _)
  obtain ⟨p', q', x, y, g1, -, -, g4, g5⟩ := ce_nd H (a := A) (b := b) (c := S p A) (fun k => hA (by
    have nn : A ≠ S p A := fun e => npA (Sfix e.symm).symm
    exact c3 nn (by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3]) (by have := Scol p A; grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3]) (by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3])))
  obtain rfl := Muniq g1 (Smi p A)
  obtain ⟨n, hn⟩ := mid x a
  obtain ⟨m, hm⟩ := mid a b
  obtain ⟨k, hk⟩ := mid c x
  have e1 := H _ _ _ _ _ _ hq hp.s hm
  have e2 := H _ _ _ _ _ _ g5.s hn hm
  have e3 := H _ _ _ _ _ _ g5 hq hk
  have e4 := H _ _ _ _ _ _ hn hp hk
  have f1 := Siso x y n
  rw [← g4.s.eq] at f1
  have f2 := Siso x p' n
  rw [← g4.eq] at f2
  have hBx := triB g4 g5
  have nyp : p' ≠ y := fun e => by
    subst e
    have := bid _ _ g4.1; subst this
    exact hbp (ident _ _ _ g5.2.symm).symm
  have cq : Col p' y q := by
    have ca : Col p' b y := by
      have := bcol (t352 hBx g5.1); grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3]
    have cc : Col p' b q := by
      have o1 := bcol hp.1
      have o2 := bcol hq.1
      have o : Col p' b c := by
        by_cases e : a = c
        · subst e
          rw [← bid _ _ hp.1]; grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3]
        · exact c3 e (by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3]) (by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3]) (by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3])
      by_cases e : b = c
      · subst e
        rw [← bid _ _ hq.1]; exact cr2 _ _
      · exact c3 e (by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3]) (by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3]) (by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3])
    exact c3 (Ne.symm hbp) (by grind [→ bcol, → Col.s1, → Col.s2, cr1, cr2, cr3]) ca cc
  have hqq : q = S x n := l418 nyp cq (by grind [cm]) (by grind [cm])
  refine ⟨p', q, x, y, hp, hq, ?_, g4, g5⟩
  by_cases e : n = x
  · subst e; rw [ident _ _ _ hn.2.symm]; exact bl _ _
  · have := Sb x n; rw [← hqq] at this
    exact ot hn.s.1 this e

section inst
open OMA.S_mo_437949

variable {Y : Type u} {B' : Y → Y → Y → Prop} {Cong : Y → Y → Y → Y → Prop}

theorem crefl (h : IsTarskiPlane B' Cong) (a b : Y) : Cong a b a b :=
  h.cong_inner_trans _ _ _ _ _ _ (h.cong_pseudo_refl b a) (h.cong_pseudo_refl b a)

theorem csymm (h : IsTarskiPlane B' Cong) {a b p q : Y} (k : Cong a b p q) : Cong p q a b :=
  h.cong_inner_trans _ _ _ _ _ _ k (crefl h a b)

theorem diff (h : IsTarskiPlane B' Cong) (a b p q : Y) :
    ({x | Cong a b x.1 x.2} : Set (Y × Y)) = {x | Cong p q x.1 x.2} ↔ Cong a b p q := by
  constructor
  · intro e
    have : (p, q) ∈ ({x | Cong p q x.1 x.2} : Set (Y × Y)) := crefl h p q
    rw [← e] at this; exact this
  · intro k
    ext ⟨x, y⟩
    exact ⟨fun r => h.cong_inner_trans _ _ _ _ _ _ k r,
      fun r => h.cong_inner_trans _ _ _ _ _ _ (csymm h k) r⟩

abbrev toGeo (h : IsTarskiPlane B' Cong) : Geo Y where
  B := B'
  L := Set (Y × Y)
  d a b := {x | Cong a b x.1 x.2}
  cm a b := (diff h _ _ _ _).2 (h.cong_pseudo_refl a b)
  ident a b c e := h.cong_identity a b c ((diff h _ _ _ _).1 e)
  seg q a b c := by
    obtain ⟨x, h1, h2⟩ := h.segment_construction q a b c
    exact ⟨x, h1, (diff h _ _ _ _).2 h2⟩
  five a b c e a' b' c' e' n h1 h2 k1 k2 k3 k4 := (diff h _ _ _ _).2
    (h.five_segment a b c e a' b' c' e' n h1 h2 ((diff h _ _ _ _).1 k1) ((diff h _ _ _ _).1 k2)
      ((diff h _ _ _ _).1 k3) ((diff h _ _ _ _).1 k4))
  bid := h.between_identity
  pasch := h.inner_pasch
  lower := h.lower_dim
  upper a b c p q k1 k2 k3 n := h.upper_dim a b c p q ((diff h _ _ _ _).1 k1)
    ((diff h _ _ _ _).1 k2) ((diff h _ _ _ _).1 k3) n

theorem final (h : IsTarskiPlane B' Cong) : ML B' Cong ↔ CE B' Cong := by
  letI := toGeo h
  have hm : ∀ x y z : Y, OMA.S_mo_437949.Mid B' Cong x y z ↔ Mi x y z := fun x y z =>
    and_congr Iff.rfl (diff h _ _ _ _).symm
  have e1 : ML B' Cong ↔ GML Y := by
    unfold ML GML
    simp only [hm]
    constructor
    · intro k a b c x y z h1 h2 h3; exact (diff h _ _ _ _).2 (k a b c x y z h1 h2 h3)
    · intro k a b c x y z h1 h2 h3; exact (diff h _ _ _ _).1 (k a b c x y z h1 h2 h3)
  have e2 : CE B' Cong ↔ GCE Y := by
    unfold CE GCE
    simp only [hm]
    exact Iff.rfl
  rw [e1, e2]
  exact ⟨ce_of_ml, ml_of_ce⟩

end inst

end OMA.Aux437949

theorem OMA.solution : type_of% @OMA.S_mo_437949.main := by
  intro X B Cong h
  exact OMA.Aux437949.final h
