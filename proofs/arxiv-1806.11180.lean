import OMAStatements.S_arxiv_1806_11180

open OMA.S_arxiv_1806_11180
namespace OMA_Helpers

variable {M : Type} {m : M → M → Prop} {C : Set (Set M)} {k : ℕ}
abbrev Env (M : Type) (k : ℕ) := Fin k → M
def V (x : Env M k → M) := ∃ i, ∀ r, x r = r i
variable {x y z : Env M k → M} {p q : Env M k → Prop}
lemma dm (a : V x) (b : V y) : FODef m C (fun r => m (x r) (y r)) := by
  obtain ⟨i,h⟩ := a
  obtain ⟨j,g⟩ := b
  simp_rw [h,g]
  exact .mem i j
lemma de (a : V x) (b : V y) : FODef m C (fun r => x r = y r) := by
  obtain ⟨i,h⟩ := a
  obtain ⟨j,g⟩ := b
  simp_rw [h,g]
  exact .eq i j
lemma dc {A : Set M} (h : A ∈ C) (a : V x) : FODef m C (fun r => x r ∈ A) := by
  obtain ⟨i,g⟩ := a
  simp_rw [g]
  exact .cls A h i
lemma dex {f : Env M k → M → Prop}
    (h : FODef m C (fun r : Env M (k+1) => f (Fin.tail r) (r 0))) :
    FODef m C (fun r => ∃ a, f r a) := by
  simpa using h.ex
lemma dal {f : Env M k → M → Prop}
    (h : FODef m C (fun r : Env M (k+1) => f (Fin.tail r) (r 0))) :
    FODef m C (fun r => ∀ a, f r a) := by
  simpa using h.not.ex.not
lemma dor (a : FODef m C p) (b : FODef m C q) :
    FODef m C (fun r => p r ∨ q r) := by
  convert (a.not.and b.not).not using 1
  ext
  tauto
lemma dimp (a : FODef m C p) (b : FODef m C q) :
    FODef m C (fun r => p r → q r) := by
  simpa using (a.and b.not).not
lemma diff (a : FODef m C p) (b : FODef m C q) :
    FODef m C (fun r => p r ↔ q r) := by
  simpa only [iff_iff_implies_and_implies] using (dimp a b).and (dimp b a)
lemma dk (a : V x) (b : V y) (c : V z) :
    FODef m C (fun r => IsKPair m (x r) (y r) (z r)) := by
  obtain ⟨i,u⟩ := a
  obtain ⟨j,v⟩ := b
  obtain ⟨l,w⟩ := c
  rw [funext u, funext v, funext w]
  unfold IsKPair
  repeat' first | assumption | apply FODef.and | apply dor | apply dal | apply dex | apply diff | apply dimp | apply FODef.not | apply de | apply dm | exact ⟨_, fun _ => rfl⟩

variable {X R W : Set M}
def H (m : M → M → Prop) (a b : M) := ∃ h l, IsKPair m b h l ∧ m a h
def A (m : M → M → Prop) (a b : M) := a = b ∨ H m a b
def Lab (m : M → M → Prop) (a b : M) := ∃ h, IsKPair m a h b
def Root (m : M → M → Prop) (a : M) := ∀ b, ¬ m b a
def E (m : M → M → Prop) (X R : Set M) (a b : M) :=
  a ≠ b ∧ (∀ t, H m t b ↔ A m t a) ∧
  ∃ l, Lab m b l ∧ l ∈ X ∧ (Root m a ∨ ∃ u, Lab m a u ∧ RelMem m R l u)
def Good (m : M → M → Prop) (X R : Set M) (y : M) :=
  (∃ e, Root m e ∧ A m e y) ∧
  ¬ H m y y ∧
  (∀ a b, A m a b → A m b y → A m a y) ∧
  (∀ a b, A m a y → A m b y → A m a b ∨ A m b a) ∧
  (∀ a, A m a y → A m y a → a = y) ∧
  (∀ a, H m a y → ∃ b, E m X R a b ∧ A m b y)
def T (m : M → M → Prop) (X R : Set M) (q : M) :=
  ∀ y, A m y q → Good m X R y
lemma dH (vx : V x) (vy : V y) :
    FODef m C (fun r => H m (x r) (y r)) := by
  obtain ⟨_,hx⟩ := vx
  obtain ⟨_,hy⟩ := vy
  rw [funext hx, funext hy]
  unfold H
  repeat' first | apply dk | apply dex | apply FODef.and | apply dm | exact ⟨_, fun _ => rfl⟩
lemma dA (vx : V x) (vy : V y) :
    FODef m C (fun r => A m (x r) (y r)) := by
  obtain ⟨_,hx⟩ := vx
  obtain ⟨_,hy⟩ := vy
  rw [funext hx, funext hy]
  unfold A
  repeat' first | apply dH | apply dor | apply de | exact ⟨_, fun _ => rfl⟩
lemma dLab (vx : V x) (vy : V y) :
    FODef m C (fun r => Lab m (x r) (y r)) := by
  obtain ⟨_,hx⟩ := vx
  obtain ⟨_,hy⟩ := vy
  rw [funext hx, funext hy]
  unfold Lab
  repeat' first | apply dk | apply dex | exact ⟨_, fun _ => rfl⟩
lemma dRoot (vx : V x) :
    FODef m C (fun r => Root m (x r)) := by
  obtain ⟨_,hx⟩ := vx
  rw [funext hx]
  unfold Root
  repeat' first | apply dal | apply FODef.not | apply dm | exact ⟨_, fun _ => rfl⟩
lemma dRelMem (hR : R ∈ C) (vx : V x) (vy : V y) :
    FODef m C (fun r => RelMem m R (x r) (y r)) := by
  obtain ⟨_,hx⟩ := vx
  obtain ⟨_,hy⟩ := vy
  rw [funext hx, funext hy]
  unfold RelMem
  repeat' first | apply dk | apply dex | apply FODef.and | apply dc | assumption | exact ⟨_, fun _ => rfl⟩
lemma dE (hX : X ∈ C) (hR : R ∈ C) (vx : V x) (vy : V y) :
    FODef m C (fun r => E m X R (x r) (y r)) := by
  obtain ⟨_,hx⟩ := vx
  obtain ⟨_,hy⟩ := vy
  rw [funext hx, funext hy]
  unfold E
  repeat' first | apply dA | apply dH | apply dLab | apply dRoot | apply dRelMem | apply dc | assumption | apply FODef.and | apply FODef.not | apply dex | apply dal | apply diff | apply dor | apply de | exact ⟨_, fun _ => rfl⟩
lemma dGood (hX : X ∈ C) (hR : R ∈ C) (vx : V x) :
    FODef m C (fun r => Good m X R (x r)) := by
  obtain ⟨_,hx⟩ := vx
  rw [funext hx]
  unfold Good
  repeat' first | apply dE | apply dA | apply dH | apply dRoot | assumption | apply FODef.and | apply dal | apply FODef.not | apply dimp | apply dex | apply dor | apply de | exact ⟨_, fun _ => rfl⟩
lemma dT (hX : X ∈ C) (hR : R ∈ C) (vx : V x) :
    FODef m C (fun r => T m X R (x r)) := by
  obtain ⟨_,hx⟩ := vx
  rw [funext hx]
  unfold T
  repeat' first | apply dGood | apply dA | assumption | apply dal | apply dimp | exact ⟨_, fun _ => rfl⟩

def B (m : M → M → Prop) (X R : Set M) (p c x : M) :=
  E m X R p c ∧ A m c x
def L (m : M → M → Prop) (X R W : Set M) (x y : M) :=
  A m y x ∨ ∃ p c d, B m X R p c x ∧ B m X R p d y ∧ c ≠ d ∧ RelMem m W c d
lemma dB (hX : X ∈ C) (hR : R ∈ C) (vx : V x) (vy : V y) (vz : V z) :
    FODef m C (fun r => B m X R (x r) (y r) (z r)) := by
  obtain ⟨_,hx⟩ := vx
  obtain ⟨_,hy⟩ := vy
  obtain ⟨_,hz⟩ := vz
  rw [funext hx, funext hy, funext hz]
  unfold B
  repeat' first | apply dE | apply dA | assumption | apply FODef.and | exact ⟨_, fun _ => rfl⟩
lemma dL (hX : X ∈ C) (hR : R ∈ C) (hW : W ∈ C) (vx : V x) (vy : V y) :
    FODef m C (fun r => L m X R W (x r) (y r)) := by
  obtain ⟨_,hx⟩ := vx
  obtain ⟨_,hy⟩ := vy
  rw [funext hx, funext hy]
  unfold L
  repeat' first | apply dB | apply dA | apply dRelMem | assumption | apply dor | apply dex | apply FODef.and | apply FODef.not | apply de | exact ⟨_, fun _ => rfl⟩

variable {a b c d p₁ q₁ t x₁ y₁ z₁ : M}
lemma kinj (u : IsKPair m p₁ a b) (v : IsKPair m p₁ c d) : a = c ∧ b = d := by
  obtain ⟨i,j,hi,hj,hp⟩ := u
  obtain ⟨s,t,hs,ht,hq⟩ := v
  have h1 := (hq i).mp ((hp i).mpr (.inl rfl))
  have h2 := (hq j).mp ((hp j).mpr (.inr rfl))
  have h3 := (hp t).mp ((hq t).mpr (.inr rfl))
  have := hi c
  have := hj b
  have := ht d
  have := hs c
  grind
lemma Lab.unique (u : Lab m a b) (v : Lab m a c) : b = c := by
  obtain ⟨_,u⟩ := u
  obtain ⟨_,v⟩ := v
  exact (kinj u v).2
lemma Root.no (u : Root m a) (v : Lab m a b) : False := by
  obtain ⟨_,i,j,_,_,hp⟩ := v
  exact u i ((hp i).mpr (.inl rfl))
lemma Root.only (u : Root m a) (v : A m b a) : b = a := by
  rcases v with v | ⟨h,l,k,_⟩
  · exact v
  exact (u.no (b := l) ⟨h,k⟩).elim
lemma ar (a : M) : A m a a := .inl rfl
lemma T.g (u : T m X R a) : Good m X R a := u a (ar a)
lemma T.tr (u : T m X R c) (v : A m a b) (w : A m b c) : A m a c :=
  u.g.2.2.1 a b v w
lemma T.sub (u : T m X R b) (v : A m a b) : T m X R a :=
  fun _ w => u _ (u.tr w v)
lemma T.lin (u : T m X R c) (v : A m a c) (w : A m b c) : A m a b ∨ A m b a :=
  u.g.2.2.2.1 a b v w
lemma T.anti (u : T m X R b) (v : A m a b) (w : A m b a) : a = b :=
  u.g.2.2.2.2.1 a v w
lemma T.step (u : T m X R b) (v : A m a b) (w : a ≠ b) : ∃ c, B m X R a c b :=
  u.g.2.2.2.2.2 a (v.resolve_left w)
lemma E.up (u : E m X R a b) : A m a b := .inr ((u.2.1 a).mpr (ar a))
lemma E.down (u : E m X R a b) (v : A m c b) : c = b ∨ A m c a :=
  v.imp_right (u.2.1 c).mp
lemma B.up (u : B m X R a b c) (v : T m X R c) : A m a c := v.tr u.1.up u.2
lemma B.ne (u : B m X R a b c) (v : T m X R c) : a ≠ c := by
  rintro rfl
  exact u.1.1 (v.anti u.2 u.1.up).symm
lemma B.unique (u : B m X R a b d) (v : B m X R a c d) (w : T m X R d) : b = c := by
  rcases w.lin u.2 v.2 with h|h
  · exact (v.1.down h).resolve_right (fun g => u.1.1 ((w.sub u.2).anti u.1.up g))
  · exact ((u.1.down h).resolve_right (fun g => v.1.1 ((w.sub v.2).anti v.1.up g))).symm

-- comprehension
lemma comp (G : GBCMinus M m C) {Q : M → Prop}
    (h : FODef m C (fun r : Env M 1 => Q (r 0))) : {t | Q t} ∈ C := by
  simpa using G.class_comp _ h Fin.elim0
lemma comp1 (G : GBCMinus M m C) {Q : M → M → Prop} (a : M)
    (h : FODef m C (fun r : Env M 2 => Q (r 1) (r 0))) : {t | Q a t} ∈ C := by
  simpa using G.class_comp _ h (fun _ => a)
lemma comp2 (G : GBCMinus M m C) {Q : M → M → M → Prop} (a b : M)
    (h : FODef m C (fun r : Env M 3 => Q (r 1) (r 2) (r 0))) : {t | Q a b t} ∈ C := by
  simpa using G.class_comp _ h ![a, b]

lemma mx (G : GBCMinus M m C) (hX : X ∈ C) (wf : IsClassWellFounded m C R X)
    {Q : Set M} (hQ : Q ∈ C) (h : Q.Nonempty) :
    ∃ t ∈ Q, ∀ c, E m X R t c → c ∉ Q := by
  have hZ : {l | l ∈ X ∧ ∃ t, t ∈ Q ∧ Lab m t l} ∈ C := by
    apply comp G
    repeat' first | apply dLab | apply dc | assumption | apply dex | apply FODef.and | exact ⟨_, fun _ => rfl⟩
  by_cases hn : {l | l ∈ X ∧ ∃ t, t ∈ Q ∧ Lab m t l}.Nonempty
  · obtain ⟨l, ⟨_, t, ht, hl⟩, hmin⟩ := wf.2 _ hZ (fun _ h => h.1) hn
    refine ⟨t, ht, fun c hc hcQ => ?_⟩
    obtain ⟨_, _, l', h1, h2, h3⟩ := hc
    rcases h3 with h3 | ⟨u, h3, h4⟩
    · exact h3.no hl
    · obtain rfl := h3.unique hl
      exact hmin l' ⟨h2, c, hcQ, h1⟩ h4
  · obtain ⟨t, ht⟩ := h
    refine ⟨t, ht, fun c hc hcQ => hn ?_⟩
    obtain ⟨_, _, l', h1, h2, _⟩ := hc
    exact ⟨l', h2, c, hcQ, h1⟩

lemma rootA (G : GBCMinus M m C) (u : T m X R a) (e : Root m b) : A m b a := by
  obtain ⟨f, hf, h⟩ := u.g.1
  rwa [G.ext b f fun z => ⟨fun h => (e z h).elim, fun h => (hf z h).elim⟩]

lemma meet (G : GBCMinus M m C) (hX : X ∈ C) (wf : IsClassWellFounded m C R X)
    (ha : T m X R a) (hb : T m X R b) :
    A m a b ∨ A m b a ∨ ∃ p c d, B m X R p c a ∧ B m X R p d b ∧ c ≠ d := by
  have hQ : {t | A m t a ∧ A m t b} ∈ C := by
    apply comp2 G (Q := fun a b t => A m t a ∧ A m t b)
    repeat' first | apply dA | apply FODef.and | exact ⟨_, fun _ => rfl⟩
  obtain ⟨e, he, _⟩ := ha.g.1
  obtain ⟨t, ⟨h1, h2⟩, h3⟩ := mx G hX wf hQ ⟨e, rootA G ha he, rootA G hb he⟩
  by_cases h4 : t = a
  · subst h4; exact .inl h2
  by_cases h5 : t = b
  · subst h5; exact .inr (.inl h1)
  obtain ⟨c, hc⟩ := ha.step h1 h4
  obtain ⟨d, hd⟩ := hb.step h2 h5
  refine .inr (.inr ⟨t, c, d, hc, hd, ?_⟩)
  rintro rfl
  exact h3 c hc.1 ⟨hc.2, hd.2⟩

lemma tot (G : GBCMinus M m C) (hX : X ∈ C) (wf : IsClassWellFounded m C R X)
    (hW : IsClassWellOrder m C W Set.univ) (ha : T m X R a) (hb : T m X R b) :
    L m X R W a b ∨ L m X R W b a := by
  rcases meet G hX wf ha hb with h | h | ⟨p, c, d, h1, h2, h3⟩
  · exact .inr (.inl h)
  · exact .inl (.inl h)
  · rcases hW.2.2.2.2.1 c d trivial trivial with h | h
    · exact .inl (.inr ⟨p, c, d, h1, h2, h3, h⟩)
    · exact .inr (.inr ⟨p, d, c, h2, h1, h3.symm, h⟩)

-- if p is a proper ancestor of q, the child of p towards x (above q) is below q
lemma B.pull (hx : T m X R x₁) (u : B m X R p₁ c x₁) (hq : A m q₁ x₁) (h : A m p₁ q₁)
    (hn : p₁ ≠ q₁) : A m c q₁ := by
  obtain ⟨e, he⟩ := (hx.sub hq).step h hn
  obtain rfl := B.unique ⟨he.1, hx.tr he.2 hq⟩ u hx
  exact he.2

lemma anti (hW : IsClassWellOrder m C W Set.univ) (ha : T m X R a) (hb : T m X R b)
    (u : L m X R W a b) (v : L m X R W b a) : a = b := by
  rcases u with u | ⟨p, c, d, u1, u2, u3, u4⟩ <;> rcases v with v | ⟨q, c', d', v1, v2, v3, v4⟩
  · exact hb.anti v u
  · exact (v3 (B.unique ⟨v1.1, ha.tr v1.2 u⟩ v2 ha)).elim
  · exact (u3 (B.unique ⟨u1.1, hb.tr u1.2 v⟩ u2 hb)).elim
  · exfalso
    by_cases h : p = q
    · subst h
      obtain rfl := u1.unique v2 ha
      obtain rfl := u2.unique v1 hb
      exact u3 (hW.2.2.1 _ _ trivial trivial u4 v4)
    · rcases ha.lin (u1.up ha) (v2.up ha) with g | g
      · have h1 := u1.pull ha (v2.up ha) g h
        have h2 := u2.pull hb (v1.up hb) g h
        exact u3 (B.unique ⟨u1.1, h1⟩ ⟨u2.1, h2⟩ (ha.sub (v2.up ha)))
      · have h1 := v1.pull hb (u2.up hb) g (Ne.symm h)
        have h2 := v2.pull ha (u1.up ha) g (Ne.symm h)
        exact v3 (B.unique ⟨v1.1, h1⟩ ⟨v2.1, h2⟩ (ha.sub (u1.up ha)))

lemma trans (hW : IsClassWellOrder m C W Set.univ) (ha : T m X R a) (hb : T m X R b)
    (hc : T m X R c) (u : L m X R W a b) (v : L m X R W b c) : L m X R W a c := by
  rcases u with u | ⟨p, e, d, u1, u2, u3, u4⟩ <;> rcases v with v | ⟨q, e', d', v1, v2, v3, v4⟩
  · exact .inl (ha.tr v u)
  · exact .inr ⟨q, e', d', ⟨v1.1, ha.tr v1.2 u⟩, v2, v3, v4⟩
  · rcases hb.lin u2.2 v with h | h
    · exact .inr ⟨p, e, d, u1, ⟨u2.1, h⟩, u3, u4⟩
    · rcases u2.1.down h with h | h
      · subst h
        exact .inr ⟨p, e, c, u1, ⟨u2.1, ar _⟩, u3, u4⟩
      · exact .inl (ha.tr h (u1.up ha))
  · by_cases h : p = q
    · subst h
      obtain rfl := u2.unique v1 hb
      refine .inr ⟨p, e, d', u1, v2, ?_, hW.2.2.2.1 _ _ _ trivial trivial trivial u4 v4⟩
      rintro rfl
      exact u3 (hW.2.2.1 _ _ trivial trivial u4 v4)
    · rcases hb.lin (u2.up hb) (v1.up hb) with g | g
      · have h1 := u2.pull hb (v1.up hb) g h
        exact .inr ⟨p, e, d, u1, ⟨u2.1, hc.tr h1 (v2.up hc)⟩, u3, u4⟩
      · have h1 := v1.pull hb (u2.up hb) g (Ne.symm h)
        exact .inr ⟨q, e', d', ⟨v1.1, ha.tr h1 (u1.up ha)⟩, v2, v3, v4⟩

lemma least (G : GBCMinus M m C) (hX : X ∈ C) (hR : R ∈ C) (hWC : W ∈ C)
    (wf : IsClassWellFounded m C R X)
    (hW : IsClassWellOrder m C W Set.univ) {Y : Set M} (hY : Y ∈ C)
    (hT : ∀ y ∈ Y, T m X R y) (hn : Y.Nonempty) : ∃ t ∈ Y, ∀ y ∈ Y, L m X R W t y := by
  have hQ : {t | (∃ y, y ∈ Y ∧ A m t y) ∧ ∀ q c, B m X R q c t →
      ∀ d y, y ∈ Y → B m X R q d y → RelMem m W c d} ∈ C := by
    apply comp G
    repeat' first | apply dA | apply dB | apply dRelMem | apply dc | assumption | apply dex | apply dal | apply dimp | apply FODef.and | exact ⟨_, fun _ => rfl⟩
  obtain ⟨y0, hy0⟩ := hn
  obtain ⟨e, he, _⟩ := (hT y0 hy0).g.1
  obtain ⟨t, ⟨⟨y, hy, hty⟩, h2⟩, h3⟩ := mx G hX wf hQ ⟨e, ⟨y0, hy0, rootA G (hT _ hy0) he⟩, by
    intro q c hB
    have h1 := he.only hB.2
    subst h1
    exact (hB.1.1 (he.only hB.1.up)).elim⟩
  have tT := (hT y hy).sub hty
  have key : ∀ y ∈ Y, A m t y → t = y := by
    intro y hy hty
    by_contra hne
    obtain ⟨c0, hc0⟩ := (hT y hy).step hty hne
    have hD : {c | ∃ y, y ∈ Y ∧ B m X R t c y} ∈ C := by
      apply comp1 G (Q := fun t c => ∃ y, y ∈ Y ∧ B m X R t c y)
      repeat' first | apply dB | apply dc | assumption | apply dex | apply FODef.and | exact ⟨_, fun _ => rfl⟩
    obtain ⟨c, ⟨y', hy', hc⟩, hmin⟩ := hW.2.2.2.2.2 _ hD (Set.subset_univ _) ⟨c0, y, hy, hc0⟩
    refine h3 c hc.1 ⟨⟨y', hy', hc.2⟩, ?_⟩
    intro q c' hB d y2 hy2 hd
    have cT := (hT y' hy').sub hc.2
    rcases hc.1.down hB.2 with h | h
    · subst h
      have hqt : q = t := by
        rcases hc.1.down hB.1.up with h | h
        · exact (hB.1.1 h).elim
        · rcases hB.1.down hc.1.up with h' | h'
          · exact (hc.1.1 h').elim
          · exact tT.anti h h'
      subst hqt
      exact hmin d ⟨y2, hy2, hd⟩
    · exact h2 q c' ⟨hB.1, h⟩ d y2 hy2 hd
  obtain rfl := key y hy hty
  refine ⟨t, hy, fun y' hy' => ?_⟩
  rcases meet G hX wf tT (hT y' hy') with h | h | ⟨p, c, d, h1, h2', h4⟩
  · obtain rfl := key y' hy' h
    exact .inl h
  · exact .inl h
  · exact .inr ⟨p, c, d, h1, h2', h4, h2 p c h1 d y' hy' h2'⟩

lemma pr (G : GBCMinus M m C) (a b : M) : ∃ p, IsKPair m p a b := by
  obtain ⟨i, hi⟩ := G.pair a a
  obtain ⟨j, hj⟩ := G.pair a b
  obtain ⟨p, hp⟩ := G.pair i j
  exact ⟨p, i, j, by simpa using hi, hj, hp⟩

lemma T.child (u : T m X R a) (h : E m X R a b) : T m X R b := by
  have nb : ¬ A m b a := fun g => h.1 (u.anti g h.up).symm
  have up : ∀ {y}, A m y a → A m y b := fun g => .inr ((h.2.1 _).mpr g)
  intro y hy
  rcases h.down hy with rfl | hy
  swap
  · exact u y hy
  refine ⟨?_, fun g => nb ((h.2.1 _).mp g), ?_, ?_, ?_, ?_⟩
  · obtain ⟨e, he, g⟩ := u.g.1
    exact ⟨e, he, up g⟩
  · intro s t g1 g2
    rcases h.down g2 with rfl | g2
    · exact g1
    · exact up (u.tr g1 g2)
  · intro s t g1 g2
    rcases h.down g1 with rfl | g3
    · exact .inr g2
    rcases h.down g2 with rfl | g4
    · exact .inl g1
    exact u.lin g3 g4
  · intro s g1 g2
    rcases h.down g1 with rfl | g3
    · rfl
    exact (nb (u.tr g2 g3)).elim
  · intro s g
    have g := (h.2.1 _).mp g
    by_cases hs : s = a
    · subst hs
      exact ⟨y, h, ar _⟩
    · obtain ⟨c, hc⟩ := u.step g hs
      exact ⟨c, hc.1, up hc.2⟩

lemma ext (G : GBCMinus M m C) (u : T m X R a) (hb : b ∈ X)
    (h : Root m a ∨ ∃ u, Lab m a u ∧ RelMem m R b u) : ∃ c, E m X R a c ∧ Lab m c b := by
  have hs : ∃ s, ∀ t, m t s ↔ A m t a := by
    obtain ⟨i, hi⟩ := G.pair a a
    rcases h with h | ⟨l, ⟨g, hg⟩, _⟩
    · refine ⟨i, fun t => ?_⟩
      rw [hi]
      exact ⟨fun h => .inl (by simpa using h), fun g => .inl (h.only g)⟩
    · obtain ⟨j, hj⟩ := G.pair g i
      obtain ⟨s, hs⟩ := G.union j
      refine ⟨s, fun t => ?_⟩
      rw [hs]
      constructor
      · rintro ⟨y, h1, h2⟩
        rcases (hj y).mp h1 with rfl | rfl
        · exact .inr ⟨_, _, hg, h2⟩
        · exact .inl (by simpa using (hi t).mp h2)
      · rintro (rfl | ⟨g', l', h1, h2⟩)
        · exact ⟨i, (hj i).mpr (.inr rfl), (hi _).mpr (.inl rfl)⟩
        · obtain ⟨rfl, _⟩ := kinj h1 hg
          exact ⟨g', (hj _).mpr (.inl rfl), h2⟩
  obtain ⟨s, hs⟩ := hs
  obtain ⟨c, hc⟩ := pr G s b
  have hH : ∀ t, H m t c ↔ A m t a := by
    intro t
    constructor
    · rintro ⟨s', l, h1, h2⟩
      obtain ⟨rfl, _⟩ := kinj h1 hc
      exact (hs t).mp h2
    · intro h
      exact ⟨s, b, hc, (hs t).mpr h⟩
  refine ⟨c, ⟨?_, hH, b, ⟨s, hc⟩, hb, h⟩, s, hc⟩
  rintro rfl
  exact u.g.2.1 ((hH a).mpr (ar a))

lemma rootT (e : Root m a) : T m X R a := by
  intro y hy
  obtain rfl := e.only hy
  have nH : ∀ s, ¬ H m s y := fun s ⟨g, l, h, _⟩ => e.no (b := l) ⟨g, h⟩
  refine ⟨⟨y, e, ar _⟩, nH y, ?_, ?_, fun s h _ => e.only h, fun s h => (nH s h).elim⟩
  · intro s t h1 h2
    obtain rfl := e.only h2
    exact h1
  · intro s t h1 h2
    obtain rfl := e.only h2
    exact .inl h1

lemma relset (G : GBCMinus M m C) (Q : M → M → Prop) (a b : M) :
    RelMem m {p | ∃ x y, IsKPair m p x y ∧ Q x y} a b ↔ Q a b := by
  constructor
  · rintro ⟨p, ⟨x, y, h1, h2⟩, h3⟩
    obtain ⟨rfl, rfl⟩ := kinj h1 h3
    exact h2
  · intro h
    obtain ⟨p, hp⟩ := pr G a b
    exact ⟨p, ⟨a, b, hp, h⟩, hp⟩

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_arxiv_1806_11180.main := by
  intro M m C X R G hX hR wf
  obtain ⟨W, hWC, hW⟩ := G.global_well_order
  let Q : M → M → Prop := fun x y => T m X R x ∧ T m X R y ∧ L m X R W x y
  let P : M → M → Prop := fun x t => x ∈ X ∧ T m X R t ∧ Lab m t x ∧
    ∀ s, T m X R s → Lab m s x → L m X R W t s
  have hP : ∀ x ∈ X, ∃ t, P x t := by
    intro x hx
    obtain ⟨e, he⟩ := G.empty
    obtain ⟨c, hc, hl⟩ := ext G (rootT (X := X) (R := R) he) hx (.inl he)
    have hY : {t | T m X R t ∧ Lab m t x} ∈ C := by
      apply comp1 G (Q := fun x t => T m X R t ∧ Lab m t x)
      repeat' first | apply dT | apply dLab | assumption | apply FODef.and | exact ⟨_, fun _ => rfl⟩
    obtain ⟨t, ht, h⟩ := least G hX hR hWC wf hW hY (fun _ h => h.1) ⟨c, (rootT he).child hc, hl⟩
    exact ⟨t, hx, ht.1, ht.2, fun s h1 h2 => h s ⟨h1, h2⟩⟩
  refine ⟨{t | T m X R t}, {p | ∃ x y, IsKPair m p x y ∧ Q x y},
    {p | ∃ x y, IsKPair m p x y ∧ P x y}, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply comp G
    exact dT hX hR ⟨_, fun _ => rfl⟩
  · apply comp G
    dsimp only [Q]
    repeat' first | apply dk | apply dT | apply dL | assumption | apply dex | apply FODef.and | exact ⟨_, fun _ => rfl⟩
  · apply comp G
    dsimp only [P]
    repeat' first | apply dk | apply dT | apply dL | apply dLab | apply dc | assumption | apply dex | apply dal | apply dimp | apply FODef.and | exact ⟨_, fun _ => rfl⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro p ⟨x, y, h, h1, h2, _⟩
      exact ⟨x, y, h1, h2, h⟩
    · intro x hx
      exact (relset G Q _ _).mpr ⟨hx, hx, .inl (ar x)⟩
    · intro x y hx hy h1 h2
      exact anti hW hx hy ((relset G Q _ _).mp h1).2.2 ((relset G Q _ _).mp h2).2.2
    · intro x y z hx hy hz h1 h2
      exact (relset G Q _ _).mpr ⟨hx, hz, trans hW hx hy hz ((relset G Q _ _).mp h1).2.2
        ((relset G Q _ _).mp h2).2.2⟩
    · intro x y hx hy
      rw [relset G Q, relset G Q]
      exact (tot G hX wf hW hx hy).imp (fun h => ⟨hx, hy, h⟩) (fun h => ⟨hy, hx, h⟩)
    · intro Y hY hs hn
      obtain ⟨t, ht, h⟩ := least G hX hR hWC wf hW hY hs hn
      exact ⟨t, ht, fun y hy => (relset G Q _ _).mpr ⟨hs ht, hs hy, h y hy⟩⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rintro p ⟨x, y, h, h1, h2, _⟩
      exact ⟨x, y, .inl h1, .inr h2, h⟩
    · rintro p ⟨x, y, h, h1, h2, _⟩
      exact ⟨x, y, h1, h2, h⟩
    · intro x hx
      obtain ⟨t, ht⟩ := hP x hx
      exact ⟨t, ht.2.1, (relset G P _ _).mpr ht⟩
    · intro x s t h1 h2
      have h1 := (relset G P _ _).mp h1
      have h2 := (relset G P _ _).mp h2
      exact anti hW h1.2.1 h2.2.1 (h1.2.2.2 _ h2.2.1 h2.2.2.1) (h2.2.2.2 _ h1.2.1 h1.2.2.1)
  · intro a b s t ha hb hab h1 h2
    have h1 := (relset G P _ _).mp h1
    have h2 := (relset G P _ _).mp h2
    obtain ⟨c, hc, hl⟩ := ext G h2.2.1 ha (.inr ⟨b, h2.2.2.1, hab⟩)
    have cT := h2.2.1.child hc
    have l1 := h1.2.2.2 c cT hl
    have l2 : L m X R W c t := .inl hc.up
    refine ⟨(relset G Q _ _).mpr ⟨h1.2.1, h2.2.1, trans hW h1.2.1 cT h2.2.1 l1 l2⟩, ?_⟩
    rintro rfl
    exact hc.1 (anti hW h1.2.1 cT l1 l2)
