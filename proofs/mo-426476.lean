import OMAStatements.S_mo_426476

namespace OMA.P_mo_426476

open OMA.S_mo_426476

universe u

abbrev Lang (M : Type u) := S_mo_426476.Language M
abbrev R := @S_mo_426476.Rel

variable {M : Type u} {L : Lang M}

def Def₁ (L : Lang M) (n : ℕ) (p : M → Prop) : Prop :=
  ∀ {Γ f}, Term L Γ n f → Strat L Γ (fun e => p (f e))

def Def₂ (L : Lang M) (n m : ℕ) (p : M → M → Prop) : Prop :=
  ∀ {Γ f g}, Term L Γ n f → Term L Γ m g → Strat L Γ (fun e => p (f e) (g e))

theorem mkSet (N : NFU M) {n : ℕ} {p : M → Prop}
    (h : Def₁ N.toLanguage n p) : ∃ s, N.isSet s ∧ ∀ x, N.mem x s ↔ p x :=
  N.comprehension n p (h .head)

theorem mkRel (N : NFU M) {n : ℕ} {p : M → M → Prop}
    (pinj : ∀ {a b c d}, N.pair a b = N.pair c d → a = c ∧ b = d)
    (h : Def₂ N.toLanguage n n p) :
    ∃ r, N.isSet r ∧ ∀ x y, R N.toLanguage r x y ↔ p x y := by
  let q := fun w => ∃ x y, w = N.pair x y ∧ p x y
  have hq : Def₁ N.toLanguage (n + 2) q := by
    intro Γ f hf
    exact Strat.ex (n := n) (Strat.ex (n := n)
      (.and (.eq (.tail (.tail hf)) (.pair (.tail .head) .head)) (h (.tail .head) .head)))
  obtain ⟨r, hr, hR⟩ := mkSet N hq
  refine ⟨r, hr, fun x y => ?_⟩
  change N.mem (N.pair x y) r ↔ p x y
  rw [hR]
  constructor
  · rintro ⟨a, b, hab, hp⟩
    obtain ⟨rfl, rfl⟩ := pinj hab
    exact hp
  · exact fun hp => ⟨x, y, rfl, hp⟩

theorem pairInj (N : NFU M) {a b c d : M} (h : N.pair a b = N.pair c d) :
    a = c ∧ b = d := by
  have singMem : ∀ x y, N.mem (N.singleton x) (N.pair x y) :=
    fun x y => (N.pair_mem x y _).2 (Or.inl rfl)
  have firstMem : ∀ x y s, N.mem s (N.pair x y) → N.mem x s := by
    intro x y s hs
    rcases (N.pair_mem x y s).1 hs with rfl | hs
    · exact (N.singleton_mem _ _).2 rfl
    · exact (hs.2 x).2 (Or.inl rfl)
  have hac : a = c := (N.singleton_mem c a).1
    (firstMem a b (N.singleton c) (h.symm ▸ singMem c d))
  subst c
  have unionSpec : ∀ x y z, (∃ s, N.mem s (N.pair x y) ∧ N.mem z s) ↔ z = x ∨ z = y := by
    intro x y z
    constructor
    · rintro ⟨s, hs, hz⟩
      rcases (N.pair_mem x y s).1 hs with rfl | hs
      · exact Or.inl ((N.singleton_mem _ _).1 hz)
      · exact (hs.2 z).1 hz
    · intro hz
      obtain ⟨s, hs, hS⟩ := mkSet N (n := 0)
        (p := fun w => w = x ∨ w = y)
        (fun hf => .or (.eq hf (.param x)) (.eq hf (.param y)))
      exact ⟨s, (N.pair_mem x y s).2 (Or.inr ⟨hs, hS⟩), (hS z).2 hz⟩
  have hu (z : M) : z = a ∨ z = b ↔ z = a ∨ z = d := by
    rw [← unionSpec a b z, ← unionSpec a d z, h]
  refine ⟨rfl, ?_⟩
  rcases (hu b).1 (Or.inr rfl) with hb | hb
  · rcases (hu d).2 (Or.inr rfl) with hd | hd
    · exact hb.trans hd.symm
    · exact hd.symm
  · exact hb

theorem makeRel (N : NFU M) {n : ℕ} {p : M → M → Prop}
    (h : Def₂ N.toLanguage n n p) :
    ∃ r, N.isSet r ∧ ∀ x y, R N.toLanguage r x y ↔ p x y :=
  mkRel N (pairInj N) h

theorem sRel {Γ : List ℕ} {n : ℕ} {f g t : Env M Γ → M}
    (ht : Term L Γ (n + 3) t) (hf : Term L Γ n f) (hg : Term L Γ n g) :
    Strat L Γ (fun e => R L (t e) (f e) (g e)) :=
  .mem (.pair hf hg) ht

theorem sDom {Γ : List ℕ} {n : ℕ} {f t : Env M Γ → M}
    (ht : Term L Γ (n + 3) t) (hf : Term L Γ n f) :
    Strat L Γ (fun e => Dom L (t e) (f e)) :=
  sRel ht hf hf

theorem sLt {Γ : List ℕ} {n : ℕ} {f g t : Env M Γ → M}
    (ht : Term L Γ (n + 3) t) (hf : Term L Γ n f) (hg : Term L Γ n g) :
    Strat L Γ (fun e => Lt L (t e) (f e) (g e)) :=
  .and (sRel ht hf hg) (.neg (.eq hf hg))

theorem sWell {Γ : List ℕ} {n : ℕ} {f : Env M Γ → M}
    (hf : Term L Γ (n + 3) f) : Strat L Γ (fun e => Well L (f e)) := by
  refine .and ?_ (.and ?_ (.and ?_ (.and ?_ ?_)))
  · exact Strat.all (n := n) (Strat.all (n := n) (.imp
      (sRel (.tail (.tail hf)) (.tail .head) .head)
      (.and (sDom (.tail (.tail hf)) (.tail .head)) (sDom (.tail (.tail hf)) .head))))
  · have ht := Term.tail (k := n) (Term.tail (k := n) (Term.tail (k := n) hf))
    exact Strat.all (n := n) (Strat.all (n := n) (Strat.all (n := n)
      (.imp (sRel ht (.tail (.tail .head)) (.tail .head))
        (.imp (sRel ht (.tail .head) .head) (sRel ht (.tail (.tail .head)) .head)))))
  · have ht := Term.tail (k := n) (Term.tail (k := n) hf)
    exact Strat.all (n := n) (Strat.all (n := n) (.imp
      (sRel ht (.tail .head) .head) (.imp (sRel ht .head (.tail .head)) (.eq (.tail .head) .head))))
  · have ht := Term.tail (k := n) (Term.tail (k := n) hf)
    exact Strat.all (n := n) (Strat.all (n := n) (.imp
      (sDom ht (.tail .head)) (.imp (sDom ht .head)
        (.or (sRel ht (.tail .head) .head) (sRel ht .head (.tail .head))))))
  · have ht := Term.tail (k := n) (Term.tail (k := n + 1) hf)
    exact Strat.all (n := n + 1) (.imp
      (Strat.ex (n := n) (.and (.mem .head (.tail .head)) (sDom ht .head)))
      (Strat.ex (n := n) (.and (.mem .head (.tail .head)) (.and (sDom ht .head)
        (Strat.all (n := n) (.imp (.mem .head (.tail (.tail .head)))
          (.imp (sDom (.tail ht) .head) (sRel (.tail ht) (.tail .head) .head))))))))

theorem lt_of_not_rel {r x y : M} (hw : Well L r)
    (hx : Dom L r x) (hy : Dom L r y) (h : ¬ R L r x y) : Lt L r y x := by
  refine ⟨(hw.2.2.2.1 x y hx hy).resolve_left h, ?_⟩
  rintro rfl
  exact h hx

theorem lt_trans {r x y z : M} (hw : Well L r)
    (hx : Lt L r x y) (hy : Lt L r y z) : Lt L r x z := by
  refine ⟨hw.2.1 x y z hx.1 hy.1, ?_⟩
  rintro rfl
  exact hx.2 (hw.2.2.1 x y hx.1 hy.1)

theorem leastDef (N : NFU M) {n : ℕ} {p : M → Prop} {r : M}
    (hw : Well N.toLanguage r) (hp : Def₁ N.toLanguage n p)
    (hex : ∃ x, p x ∧ Dom N.toLanguage r x) :
    ∃ x, p x ∧ Dom N.toLanguage r x ∧ ∀ y, p y → Dom N.toLanguage r y →
      R N.toLanguage r x y := by
  obtain ⟨s, _, hs⟩ := mkSet N hp
  simpa only [hs] using hw.2.2.2.2 s (by simpa only [hs] using hex)

def Functional (p : M → M → Prop) : Prop :=
  ∀ ⦃x y z⦄, p x y → p x z → y = z

def InjectiveRel (p : M → M → Prop) : Prop :=
  ∀ ⦃x y z⦄, p x z → p y z → x = y

theorem pull (N : NFU M) {n m : ℕ} {p : M → M → Prop} {r : M}
    (hp : Def₂ N.toLanguage n m p) (hw : Well N.toLanguage r)
    (hfun : Functional p) (hinj : InjectiveRel p)
    (himg : ∀ x y, p x y → Dom N.toLanguage r y) :
    ∃ t, N.isSet t ∧ Well N.toLanguage t ∧
      (∀ x y, R N.toLanguage t x y ↔
        ∃ a b, p x a ∧ p y b ∧ R N.toLanguage r a b) ∧
      (∀ x, Dom N.toLanguage t x ↔ ∃ a, p x a) := by
  obtain ⟨t, ht, hR⟩ := makeRel N (n := n)
    (p := fun x y => ∃ a b, p x a ∧ p y b ∧ R N.toLanguage r a b)
    (fun hx hy => Strat.ex (n := m) (Strat.ex (n := m)
      (.and (hp (.tail (.tail hx)) (.tail .head))
        (.and (hp (.tail (.tail hy)) .head) (sRel (.param r) (.tail .head) .head)))))
  have hd (x : M) : Dom N.toLanguage t x ↔ ∃ a, p x a := by
    change R N.toLanguage t x x ↔ _
    rw [hR]
    exact ⟨fun ⟨a, _, ha, _, _⟩ => ⟨a, ha⟩, fun ⟨a, ha⟩ => ⟨a, a, ha, ha, himg x a ha⟩⟩
  refine ⟨t, ht, ⟨?_, ?_, ?_, ?_, ?_⟩, hR, hd⟩
  · intro x y h
    obtain ⟨a, b, ha, hb, _⟩ := (hR x y).1 h
    exact ⟨(hd x).2 ⟨a, ha⟩, (hd y).2 ⟨b, hb⟩⟩
  · intro x y z hxy hyz
    obtain ⟨a, b, ha, hb, hab⟩ := (hR x y).1 hxy
    obtain ⟨b', c, hb', hc, hbc⟩ := (hR y z).1 hyz
    obtain rfl := hfun hb hb'
    exact (hR x z).2 ⟨a, c, ha, hc, hw.2.1 a b c hab hbc⟩
  · intro x y hxy hyx
    obtain ⟨a, b, ha, hb, hab⟩ := (hR x y).1 hxy
    obtain ⟨b', a', hb', ha', hba⟩ := (hR y x).1 hyx
    obtain rfl := hfun hb hb'
    obtain rfl := hfun ha ha'
    obtain rfl := hw.2.2.1 a b hab hba
    exact hinj ha hb
  · intro x y hx hy
    obtain ⟨a, ha⟩ := (hd x).1 hx
    obtain ⟨b, hb⟩ := (hd y).1 hy
    exact (hw.2.2.2.1 a b (himg x a ha) (himg y b hb)).imp
      (fun h => (hR x y).2 ⟨a, b, ha, hb, h⟩) (fun h => (hR y x).2 ⟨b, a, hb, ha, h⟩)
  · intro s hex
    let q := fun y => ∃ x, N.mem x s ∧ p x y
    have hq : Def₁ N.toLanguage m q := fun hy =>
      Strat.ex (n := n) (.and (.mem .head (.param s)) (hp .head (.tail hy)))
    obtain ⟨x, hx, hdx⟩ := hex
    obtain ⟨a, ha⟩ := (hd x).1 hdx
    obtain ⟨b, ⟨w, hwS, hwb⟩, _, hmin⟩ :=
      leastDef N hw hq ⟨a, ⟨x, hx, ha⟩, himg x a ha⟩
    refine ⟨w, hwS, (hd w).2 ⟨b, hwb⟩, fun y hy hyD => ?_⟩
    obtain ⟨c, hc⟩ := (hd y).1 hyD
    exact (hR w y).2 ⟨b, c, hwb, hc, hmin c ⟨y, hy, hc⟩ (himg y c hc)⟩

theorem finiteWell (N : NFU M) {a : M} (ha : FiniteSet N.toLanguage a) :
    WellOrderable N.toLanguage a := by
  let L := N.toLanguage
  have hs : Def₁ L 1 (WellOrderable L) := by
    intro Γ f hf
    exact Strat.ex (n := 3) (.and (.isSet .head) (.and (sWell (n := 0) .head)
      (Strat.all (n := 0) (.iff (sDom (.tail .head) .head)
        (.mem .head (.tail (.tail hf)))))))
  obtain ⟨S, _, hS⟩ := mkSet N hs
  apply (hS a).1
  apply ha S
  · intro b hb
    obtain ⟨r, hr, hR⟩ := makeRel N (n := 0) (p := fun _ _ => False) (fun _ _ => .falsum)
    apply (hS b).2
    have hfalse (x y : M) : ¬ R L r x y := fun h => (hR x y).1 h
    have hd (x : M) : ¬ Dom L r x := hfalse x x
    refine ⟨r, hr, ⟨?_, ?_, ?_, ?_, ?_⟩, fun x => ⟨?_, ?_⟩⟩
    · exact fun x y h => (hfalse x y h).elim
    · exact fun x y _ h _ => (hfalse x y h).elim
    · exact fun x y h _ => (hfalse x y h).elim
    · exact fun x _ h _ => (hd x h).elim
    · rintro s ⟨x, _, hx⟩
      exact (hd x hx).elim
    · exact fun hx => (hd x hx).elim
    · exact fun hx => (hb.2 x hx).elim
  · intro b e c hb hc
    obtain ⟨r, hr, hw, hD⟩ := (hS b).1 hb
    by_cases he : N.mem e b
    · exact (hS c).2 ⟨r, hr, hw, fun x => by
        rw [hD, hc.2]
        exact ⟨Or.inl, fun h => h.elim id (fun h' => h' ▸ he)⟩⟩
    have he' : ¬ Dom L r e := fun h => he ((hD e).1 h)
    let p := fun x y => R L r x y ∨ y = e ∧ (Dom L r x ∨ x = e)
    obtain ⟨t, ht, hR⟩ := makeRel N (n := 0) (p := p) (fun hx hy =>
      .or (sRel (.param r) hx hy)
        (.and (.eq hy (.param e)) (.or (sDom (.param r) hx) (.eq hx (.param e)))))
    change (∀ x y, R L t x y ↔ p x y) at hR
    have hd (x : M) : Dom L t x ↔ Dom L r x ∨ x = e := by
      change R L t x x ↔ _
      rw [hR]
      change Dom L r x ∨ x = e ∧ (Dom L r x ∨ x = e) ↔ _
      tauto
    have hEnd := hw.1
    have hTrans := hw.2.1
    have hAnti := hw.2.2.1
    have hTotal := hw.2.2.2.1
    apply (hS c).2
    refine ⟨t, ht, ⟨?_, ?_, ?_, ?_, ?_⟩, fun x => by rw [hd, hD, hc.2]⟩
    · intro x y h
      rw [hd, hd]
      rcases (hR x y).1 h with h | ⟨rfl, hx⟩
      · exact ⟨Or.inl (hEnd _ _ h).1, Or.inl (hEnd _ _ h).2⟩
      · exact ⟨hx, Or.inr rfl⟩
    · intro x y z hxy hyz
      apply (hR x z).2
      rcases (hR x y).1 hxy with hxy | ⟨hy, hx⟩
      · rcases (hR y z).1 hyz with hyz | ⟨hz, _⟩
        · exact Or.inl (hTrans _ _ _ hxy hyz)
        · exact Or.inr ⟨hz, Or.inl (hEnd _ _ hxy).1⟩
      · rcases (hR y z).1 hyz with hyz | ⟨hz, _⟩
        · exact (he' (hy ▸ (hEnd _ _ hyz).1)).elim
        · exact Or.inr ⟨hz, hx⟩
    · intro x y hxy hyx
      rcases (hR x y).1 hxy with hxy | ⟨hy, _⟩
      · rcases (hR y x).1 hyx with hyx | ⟨hx, _⟩
        · exact hAnti _ _ hxy hyx
        · exact (he' (hx ▸ (hEnd _ _ hxy).1)).elim
      · rcases (hR y x).1 hyx with hyx | ⟨hx, _⟩
        · exact (he' (hy ▸ (hEnd _ _ hyx).1)).elim
        · exact hx.trans hy.symm
    · intro x y hx hy
      have hx' := (hd x).1 hx
      have hy' := (hd y).1 hy
      rcases hy' with hy' | hy'
      · rcases hx' with hx' | hx'
        · exact (hTotal _ _ hx' hy').imp
            (fun h => (hR x y).2 (Or.inl h)) (fun h => (hR y x).2 (Or.inl h))
        · exact Or.inr ((hR y x).2 (Or.inr ⟨hx', Or.inl hy'⟩))
      · exact Or.inl ((hR x y).2 (Or.inr ⟨hy', hx'⟩))
    · intro s hex
      by_cases hsOld : ∃ x, N.mem x s ∧ Dom L r x
      · obtain ⟨x, hx, hxD, hmin⟩ := hw.2.2.2.2 s hsOld
        refine ⟨x, hx, (hd x).2 (Or.inl hxD), fun y hy hyD => (hR x y).2 ?_⟩
        rcases (hd y).1 hyD with hy' | rfl
        · exact Or.inl (hmin y hy hy')
        · exact Or.inr ⟨rfl, Or.inl hxD⟩
      · obtain ⟨x, hx, hxD⟩ := hex
        rcases (hd x).1 hxD with hx' | rfl
        · exact (hsOld ⟨x, hx, hx'⟩).elim
        · refine ⟨x, hx, hxD, fun y hy hyD => ?_⟩
          rcases (hd y).1 hyD with hy' | rfl
          · exact (hsOld ⟨y, hy, hy'⟩).elim
          · exact hxD

/- A match is an isomorphism between two initial segments. -/
def Match (L : Lang M) (r s f : M) : Prop :=
  (∀ x y, R L f x y → Dom L r x ∧ Dom L s y) ∧
  (∀ x y a b, R L f x y → R L f a b →
    (x = a ↔ y = b) ∧ (R L r x a ↔ R L s y b)) ∧
  (∀ x y a, R L f x y → Lt L r a x → ∃ b, R L f a b ∧ Lt L s b y) ∧
  (∀ x y b, R L f x y → Lt L s b y → ∃ a, R L f a b ∧ Lt L r a x)

theorem sMatch {Γ : List ℕ} {n : ℕ} {r s f : Env M Γ → M}
    (hr : Term L Γ (n + 3) r) (hs : Term L Γ (n + 3) s) (hf : Term L Γ (n + 3) f) :
    Strat L Γ (fun e => Match L (r e) (s e) (f e)) := by
  refine .and ?_ (.and ?_ (.and ?_ ?_))
  · exact Strat.all (n := n) (Strat.all (n := n) (.imp
      (sRel (.tail (.tail hf)) (.tail .head) .head)
      (.and (sDom (.tail (.tail hr)) (.tail .head)) (sDom (.tail (.tail hs)) .head))))
  · have hr' := Term.tail (k := n) (Term.tail (k := n) (Term.tail (k := n) (Term.tail (k := n) hr)))
    have hs' := Term.tail (k := n) (Term.tail (k := n) (Term.tail (k := n) (Term.tail (k := n) hs)))
    have hf' := Term.tail (k := n) (Term.tail (k := n) (Term.tail (k := n) (Term.tail (k := n) hf)))
    have x := Term.tail (k := n) (Term.tail (k := n) (Term.tail (k := n) (Term.head (n := n) (Γ := Γ) (L := L))))
    have y := Term.tail (k := n) (Term.tail (k := n) (Term.head (n := n) (Γ := n :: Γ) (L := L)))
    exact Strat.all (n := n) (Strat.all (n := n) (Strat.all (n := n) (Strat.all (n := n)
      (.imp (sRel hf' x y) (.imp (sRel hf' (.tail .head) .head)
        (.and (.iff (.eq x (.tail .head)) (.eq y .head))
          (.iff (sRel hr' x (.tail .head)) (sRel hs' y .head))))))))
  · have hf' := Term.tail (k := n) (Term.tail (k := n) (Term.tail (k := n) hf))
    have hr' := Term.tail (k := n) (Term.tail (k := n) (Term.tail (k := n) hr))
    exact Strat.all (n := n) (Strat.all (n := n) (Strat.all (n := n)
      (.imp (sRel hf' (.tail (.tail .head)) (.tail .head)) (.imp
        (sLt hr' .head (.tail (.tail .head)))
        (Strat.ex (n := n) (.and (sRel (.tail hf') (.tail .head) .head)
          (sLt (.tail (.tail (.tail (.tail hs)))) .head (.tail (.tail .head)))))))))
  · have hf' := Term.tail (k := n) (Term.tail (k := n) (Term.tail (k := n) hf))
    have hs' := Term.tail (k := n) (Term.tail (k := n) (Term.tail (k := n) hs))
    exact Strat.all (n := n) (Strat.all (n := n) (Strat.all (n := n)
      (.imp (sRel hf' (.tail (.tail .head)) (.tail .head)) (.imp
        (sLt hs' .head (.tail .head))
        (Strat.ex (n := n) (.and (sRel (.tail hf') .head (.tail .head))
          (sLt (.tail (.tail (.tail (.tail hr)))) .head (.tail (.tail (.tail .head))))))))))

theorem agree (N : NFU M) {r s f g : M}
    (hr : Well N.toLanguage r) (hs : Well N.toLanguage s)
    (hf : Match N.toLanguage r s f) (hg : Match N.toLanguage r s g)
    {x y z : M} (hxy : R N.toLanguage f x y) (hxz : R N.toLanguage g x z) : y = z := by
  classical
  let L := N.toLanguage
  by_contra hn
  let bad := fun a => ∃ b c, R L f a b ∧ R L g a c ∧ b ≠ c
  have hbad : Def₁ L 0 bad := fun ha => Strat.ex (n := 0) (Strat.ex (n := 0)
    (.and (sRel (.param f) (.tail (.tail ha)) (.tail .head))
      (.and (sRel (.param g) (.tail (.tail ha)) .head) (.neg (.eq (.tail .head) .head)))))
  obtain ⟨a, ⟨b, c, hab, hac, hbc⟩, _, hmin⟩ :=
    leastDef N hr hbad ⟨x, ⟨y, z, hxy, hxz, hn⟩, (hf.1 x y hxy).1⟩
  have same {w v v' : M} (hwa : Lt L r w a) (hwv : R L f w v) (hwv' : R L g w v') :
      v = v' := by
    by_contra hne
    exact hwa.2 (hr.2.2.1 w a hwa.1 (hmin w ⟨v, v', hwv, hwv', hne⟩ (hf.1 w v hwv).1))
  rcases hs.2.2.2.1 b c (hf.1 a b hab).2 (hg.1 a c hac).2 with h | h
  · obtain ⟨w, hwb, hwa⟩ := hg.2.2.2 a c b hac ⟨h, hbc⟩
    obtain ⟨v, hwv, _⟩ := hf.2.2.1 a b w hab hwa
    obtain rfl := same hwa hwv hwb
    exact hwa.2 ((hf.2.1 w v a v hwv hab).1.mpr rfl)
  · obtain ⟨w, hwc, hwa⟩ := hf.2.2.2 a b c hab ⟨h, Ne.symm hbc⟩
    obtain ⟨v, hwv, _⟩ := hg.2.2.1 a c w hac hwa
    obtain rfl := same hwa hwc hwv
    exact hwa.2 ((hg.2.1 w c a c hwv hac).1.mpr rfl)

/- The union of all matches covers at least one of the two orders. -/
theorem maximal (N : NFU M) {r s : M} (hr : Well N.toLanguage r) (hs : Well N.toLanguage s) :
    ∃ f, Match N.toLanguage r s f ∧
      (∀ g x y, Match N.toLanguage r s g → R N.toLanguage g x y → R N.toLanguage f x y) ∧
      ((∀ x, Dom N.toLanguage r x → ∃ y, R N.toLanguage f x y) ∨
       (∀ y, Dom N.toLanguage s y → ∃ x, R N.toLanguage f x y)) := by
  classical
  let L := N.toLanguage
  let p := fun x y => ∃ g, Match L r s g ∧ R L g x y
  have hp : Def₂ L 0 0 p := fun hx hy => Strat.ex (n := 3)
    (.and (sMatch (n := 0) (.param r) (.param s) .head)
      (sRel .head (.tail hx) (.tail hy)))
  obtain ⟨f, _, hf⟩ := makeRel N hp
  have contains (g x y : M) (hg : Match L r s g) (h : R L g x y) :
      R L f x y := (hf x y).2 ⟨g, hg, h⟩
  have ends {x y : M} (h : R L f x y) : Dom L r x ∧ Dom L s y := by
    obtain ⟨g, hg, h⟩ := (hf x y).1 h
    exact hg.1 x y h
  have dl {x y a : M} (h : R L f x y) (ha : Lt L r a x) :
      ∃ b, R L f a b ∧ Lt L s b y := by
    obtain ⟨g, hg, h⟩ := (hf x y).1 h
    obtain ⟨b, hb, hb'⟩ := hg.2.2.1 x y a h ha
    exact ⟨b, contains g a b hg hb, hb'⟩
  have dr {x y b : M} (h : R L f x y) (hb : Lt L s b y) :
      ∃ a, R L f a b ∧ Lt L r a x := by
    obtain ⟨g, hg, h⟩ := (hf x y).1 h
    obtain ⟨a, ha, ha'⟩ := hg.2.2.2 x y b h hb
    exact ⟨a, contains g a b hg ha, ha'⟩
  have func {x y z : M} (hy : R L f x y) (hz : R L f x z) : y = z := by
    obtain ⟨g, hg, hy⟩ := (hf x y).1 hy
    obtain ⟨j, hj, hz⟩ := (hf x z).1 hz
    exact agree N hr hs hg hj hy hz
  have mono {x y a b : M} (h : R L f x y) (h' : R L f a b) (hlt : Lt L r x a) :
      Lt L s y b := by
    obtain ⟨z, hz, hzb⟩ := dl h' hlt
    obtain rfl := func h hz
    exact hzb
  have respects (x y a b : M) (h : R L f x y) (h' : R L f a b) :
      (x = a ↔ y = b) ∧ (R L r x a ↔ R L s y b) := by
    by_cases he : x = a
    · subst a
      obtain rfl := func h h'
      exact ⟨iff_of_true rfl rfl, iff_of_true (ends h).1 (ends h).2⟩
    by_cases hxa : R L r x a
    · have hlt := mono h h' ⟨hxa, he⟩
      exact ⟨iff_of_false he hlt.2, iff_of_true hxa hlt.1⟩
    · have hlt := mono h' h (lt_of_not_rel hr (ends h).1 (ends h').1 hxa)
      exact ⟨iff_of_false he (Ne.symm hlt.2),
        iff_of_false hxa (fun hyb => hlt.2 (hs.2.2.1 b y hlt.1 hyb))⟩
  have hmatch : Match L r s f :=
    ⟨fun _ _ => ends, respects, fun _ _ _ => dl, fun _ _ _ => dr⟩
  refine ⟨f, hmatch, contains, ?_⟩
  by_contra hn
  push Not at hn
  obtain ⟨⟨x, hx, hxf⟩, ⟨y, hy, hyf⟩⟩ := hn
  have hmissingX : Def₁ L 0 (fun a => ∀ b, ¬ R L f a b) :=
    fun ha => Strat.all (n := 0) (.neg (sRel (.param f) (.tail ha) .head))
  have hmissingY : Def₁ L 0 (fun b => ∀ a, ¬ R L f a b) :=
    fun hb => Strat.all (n := 0) (.neg (sRel (.param f) .head (.tail hb)))
  obtain ⟨a, haF, ha, haLeast⟩ := leastDef N hr hmissingX (p := fun a => ∀ b, ¬ R L f a b) ⟨x, hxf, hx⟩
  obtain ⟨b, hbF, hb, hbLeast⟩ := leastDef N hs hmissingY (p := fun b => ∀ a, ¬ R L f a b) ⟨y, hyf, hy⟩
  have lessX {x y : M} (h : R L f x y) : Lt L r x a := by
    apply lt_of_not_rel hr ha (ends h).1
    intro hax
    by_cases he : a = x
    · subst x
      exact haF y h
    · obtain ⟨z, hz, _⟩ := dl h ⟨hax, he⟩
      exact haF z hz
  have lessY {x y : M} (h : R L f x y) : Lt L s y b := by
    apply lt_of_not_rel hs hb (ends h).2
    intro hby
    by_cases he : b = y
    · subst y
      exact hbF x h
    · obtain ⟨z, hz, _⟩ := dr h ⟨hby, he⟩
      exact hbF z hz
  obtain ⟨g, _, hg⟩ := makeRel N (n := 0)
    (p := fun x y => R L f x y ∨ x = a ∧ y = b)
    (fun hx hy => .or (sRel (.param f) hx hy) (.and (.eq hx (.param a)) (.eq hy (.param b))))
  have hnew : Match L r s g := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x y h
      rcases (hg x y).1 h with h | ⟨hx, hy⟩
      · exact ends h
      · exact ⟨hx.symm ▸ ha, hy.symm ▸ hb⟩
    · intro x y w z h h'
      rcases (hg x y).1 h with h | ⟨hx, hy⟩ <;> rcases (hg w z).1 h' with h' | ⟨hw, hz⟩
      · exact respects x y w z h h'
      · subst w
        subst z
        exact ⟨iff_of_false (lessX h).2 (lessY h).2, iff_of_true (lessX h).1 (lessY h).1⟩
      · subst x
        subst y
        have hxa := lessX h'
        have hyb := lessY h'
        exact ⟨iff_of_false (Ne.symm hxa.2) (Ne.symm hyb.2),
          iff_of_false (fun h => hxa.2 (hr.2.2.1 w a hxa.1 h))
            (fun h => hyb.2 (hs.2.2.1 z b hyb.1 h))⟩
      · subst x
        subst y
        subst w
        subst z
        exact ⟨iff_of_true rfl rfl, iff_of_true ha hb⟩
    · intro x y w h hw
      rcases (hg x y).1 h with h | ⟨hx, hy⟩
      · obtain ⟨z, hz, hz'⟩ := dl h hw
        exact ⟨z, (hg w z).2 (Or.inl hz), hz'⟩
      · subst x
        subst y
        by_cases hwF : ∃ z, R L f w z
        · obtain ⟨z, hz⟩ := hwF
          exact ⟨z, (hg w z).2 (Or.inl hz), lessY hz⟩
        · exact (hw.2 (hr.2.2.1 w a hw.1
            (haLeast w (fun z hz => hwF ⟨z, hz⟩) (hr.1 w a hw.1).1))).elim
    · intro x y z h hz
      rcases (hg x y).1 h with h | ⟨hx, hy⟩
      · obtain ⟨w, hw, hw'⟩ := dr h hz
        exact ⟨w, (hg w z).2 (Or.inl hw), hw'⟩
      · subst x
        subst y
        by_cases hzF : ∃ w, R L f w z
        · obtain ⟨w, hw⟩ := hzF
          exact ⟨w, (hg w z).2 (Or.inl hw), lessX hw⟩
        · exact (hz.2 (hs.2.2.1 z b hz.1
            (hbLeast z (fun w hw => hzF ⟨w, hw⟩) (hs.1 z b hz.1).1))).elim
  exact haF b (contains g a b hnew ((hg a b).2 (Or.inr ⟨rfl, rfl⟩)))


def Full (L : Lang M) (r f : M) : Prop := ∀ x, Dom L r x → ∃ y, R L f x y
def Onto (L : Lang M) (s f : M) : Prop := ∀ y, Dom L s y → ∃ x, R L f x y
def RangeBelow (L : Lang M) (s f b : M) : Prop := ∀ y, (∃ x, R L f x y) ↔ Lt L s y b

def Iso (L : Lang M) (r s : M) : Prop :=
  ∃ f, Match L r s f ∧ Full L r f ∧ Onto L s f

def Short (L : Lang M) (r s : M) : Prop :=
  ∃ b f, Dom L s b ∧ Match L r s f ∧ Full L r f ∧ RangeBelow L s f b

theorem sFull {Γ : List ℕ} {n : ℕ} {r f : Env M Γ → M}
    (hr : Term L Γ (n + 3) r) (hf : Term L Γ (n + 3) f) :
    Strat L Γ (fun e => Full L (r e) (f e)) :=
  Strat.all (n := n) (.imp (sDom (.tail hr) .head) (Strat.ex (n := n)
    (sRel (.tail (.tail hf)) (.tail .head) .head)))

theorem sOnto {Γ : List ℕ} {n : ℕ} {s f : Env M Γ → M}
    (hs : Term L Γ (n + 3) s) (hf : Term L Γ (n + 3) f) :
    Strat L Γ (fun e => Onto L (s e) (f e)) :=
  Strat.all (n := n) (.imp (sDom (.tail hs) .head) (Strat.ex (n := n)
    (sRel (.tail (.tail hf)) .head (.tail .head))))

theorem sIso {Γ : List ℕ} {n : ℕ} {r s : Env M Γ → M}
    (hr : Term L Γ (n + 3) r) (hs : Term L Γ (n + 3) s) :
    Strat L Γ (fun e => Iso L (r e) (s e)) :=
  Strat.ex (n := n + 3) (.and (sMatch (.tail hr) (.tail hs) .head)
    (.and (sFull (.tail hr) .head) (sOnto (.tail hs) .head)))

theorem sShort {Γ : List ℕ} {n : ℕ} {r s : Env M Γ → M}
    (hr : Term L Γ (n + 3) r) (hs : Term L Γ (n + 3) s) :
    Strat L Γ (fun e => Short L (r e) (s e)) :=
  Strat.ex (n := n) (Strat.ex (n := n + 3)
    (.and (sDom (.tail (.tail hs)) (.tail .head))
      (.and (sMatch (.tail (.tail hr)) (.tail (.tail hs)) .head)
        (.and (sFull (.tail (.tail hr)) .head)
          (Strat.all (n := n) (.iff (Strat.ex (n := n)
            (sRel (.tail (.tail .head)) .head (.tail .head)))
            (sLt (.tail (.tail (.tail hs))) .head (.tail (.tail .head)))))))))

theorem matchOf {r s f : M}
    (hends : ∀ x y, R L f x y → Dom L r x ∧ Dom L s y)
    (horder : ∀ x y a b, R L f x y → R L f a b →
      (x = a ↔ y = b) ∧ (R L r x a ↔ R L s y b))
    (hdl : ∀ x y a, R L f x y → Lt L r a x → ∃ b, R L f a b)
    (hdr : ∀ x y b, R L f x y → Lt L s b y → ∃ a, R L f a b) :
    Match L r s f := by
  refine ⟨hends, horder, ?_, ?_⟩
  · intro x y a h ha
    obtain ⟨b, hb⟩ := hdl x y a h ha
    obtain ⟨he, hr⟩ := horder a b x y hb h
    exact ⟨b, hb, hr.1 ha.1, fun h' => ha.2 (he.2 h')⟩
  · intro x y b h hb
    obtain ⟨a, ha⟩ := hdr x y b h hb
    obtain ⟨he, hr⟩ := horder a b x y ha h
    exact ⟨a, ha, hr.2 hb.1, fun h' => hb.2 (he.1 h')⟩

theorem flipMatch (N : NFU M) {r s f : M} (hf : Match N.toLanguage r s f) :
    ∃ g, Match N.toLanguage s r g ∧ ∀ x y, R N.toLanguage g y x ↔ R N.toLanguage f x y := by
  obtain ⟨g, _, hg⟩ := makeRel N (n := 0) (p := fun y x => R N.toLanguage f x y)
    (fun hy hx => sRel (.param f) hx hy)
  refine ⟨g, ⟨?_, ?_, ?_, ?_⟩, fun x y => hg y x⟩
  · exact fun y x h => (hf.1 x y ((hg y x).1 h)).symm
  · intro y x b a h h'
    obtain ⟨he, hr⟩ := hf.2.1 x y a b ((hg y x).1 h) ((hg b a).1 h')
    exact ⟨he.symm, hr.symm⟩
  · intro y x b h hb
    obtain ⟨a, ha, hlt⟩ := hf.2.2.2 x y b ((hg y x).1 h) hb
    exact ⟨a, (hg b a).2 ha, hlt⟩
  · intro y x a h ha
    obtain ⟨b, hb, hlt⟩ := hf.2.2.1 x y a ((hg y x).1 h) ha
    exact ⟨b, (hg b a).2 hb, hlt⟩

theorem compose (N : NFU M) {r s t f g : M}
    (hf : Match N.toLanguage r s f) (hg : Match N.toLanguage s t g) :
    ∃ h, Match N.toLanguage r t h ∧
      ∀ x z, R N.toLanguage h x z ↔ ∃ y, R N.toLanguage f x y ∧ R N.toLanguage g y z := by
  let L := N.toLanguage
  obtain ⟨h, _, hh⟩ := makeRel N (n := 0) (p := fun x z => ∃ y, R L f x y ∧ R L g y z)
    (fun hx hz => Strat.ex (n := 0) (.and
      (sRel (.param f) (.tail hx) .head) (sRel (.param g) .head (.tail hz))))
  refine ⟨h, ⟨?_, ?_, ?_, ?_⟩, hh⟩
  · intro x z h'
    obtain ⟨y, hy, hz⟩ := (hh x z).1 h'
    exact ⟨(hf.1 x y hy).1, (hg.1 y z hz).2⟩
  · intro x z a c h₁ h₂
    obtain ⟨y, hxy, hyz⟩ := (hh x z).1 h₁
    obtain ⟨b, hab, hbc⟩ := (hh a c).1 h₂
    obtain ⟨he, hr⟩ := hf.2.1 x y a b hxy hab
    obtain ⟨he', hr'⟩ := hg.2.1 y z b c hyz hbc
    exact ⟨he.trans he', hr.trans hr'⟩
  · intro x z a h' ha
    obtain ⟨y, hy, hz⟩ := (hh x z).1 h'
    obtain ⟨b, hb, hby⟩ := hf.2.2.1 x y a hy ha
    obtain ⟨c, hc, hcz⟩ := hg.2.2.1 y z b hz hby
    exact ⟨c, (hh a c).2 ⟨b, hb, hc⟩, hcz⟩
  · intro x z c h' hc
    obtain ⟨y, hy, hz⟩ := (hh x z).1 h'
    obtain ⟨b, hb, hby⟩ := hg.2.2.2 y z c hz hc
    obtain ⟨a, ha, hax⟩ := hf.2.2.2 x y b hy hby
    exact ⟨a, (hh a c).2 ⟨b, ha, hb⟩, hax⟩

theorem identity (N : NFU M) {r : M} (hr : Well N.toLanguage r) :
    ∃ f, Match N.toLanguage r r f ∧ ∀ x y, R N.toLanguage f x y ↔ Dom N.toLanguage r x ∧ x = y := by
  let L := N.toLanguage
  obtain ⟨f, _, hf⟩ := makeRel N (n := 0) (p := fun x y => Dom L r x ∧ x = y)
    (fun hx hy => .and (sDom (.param r) hx) (.eq hx hy))
  refine ⟨f, matchOf ?_ ?_ ?_ ?_, hf⟩
  · intro x y h
    obtain ⟨hx, rfl⟩ := (hf x y).1 h
    exact ⟨hx, hx⟩
  · intro x y a b h h'
    obtain ⟨_, rfl⟩ := (hf x y).1 h
    obtain ⟨_, rfl⟩ := (hf a b).1 h'
    exact ⟨Iff.rfl, Iff.rfl⟩
  · intro x y a _ ha
    exact ⟨a, (hf a a).2 ⟨(hr.1 a x ha.1).1, rfl⟩⟩
  · intro x y b _ hb
    exact ⟨b, (hf b b).2 ⟨(hr.1 b y hb.1).1, rfl⟩⟩

theorem isoRefl (N : NFU M) {r : M} (hr : Well N.toLanguage r) : Iso N.toLanguage r r := by
  obtain ⟨f, hf, h⟩ := identity N hr
  exact ⟨f, hf, fun x hx => ⟨x, (h x x).2 ⟨hx, rfl⟩⟩, fun x hx => ⟨x, (h x x).2 ⟨hx, rfl⟩⟩⟩

theorem isoSymm (N : NFU M) {r s : M} (h : Iso N.toLanguage r s) : Iso N.toLanguage s r := by
  obtain ⟨f, hf, hfull, honto⟩ := h
  obtain ⟨g, hg, he⟩ := flipMatch N hf
  exact ⟨g, hg, fun y hy => Exists.imp (fun x h => (he x y).2 h) (honto y hy),
    fun x hx => Exists.imp (fun y h => (he x y).2 h) (hfull x hx)⟩

theorem isoTrans (N : NFU M) {r s t : M}
    (h₁ : Iso N.toLanguage r s) (h₂ : Iso N.toLanguage s t) : Iso N.toLanguage r t := by
  obtain ⟨f, hf, hfL, hfR⟩ := h₁
  obtain ⟨g, hg, hgL, hgR⟩ := h₂
  obtain ⟨k, hk, he⟩ := compose N hf hg
  refine ⟨k, hk, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy⟩ := hfL x hx
    obtain ⟨z, hz⟩ := hgL y (hf.1 x y hy).2
    exact ⟨z, (he x z).2 ⟨y, hy, hz⟩⟩
  · intro z hz
    obtain ⟨y, hy⟩ := hgR z hz
    obtain ⟨x, hx⟩ := hfR y (hg.1 y z hy).1
    exact ⟨x, (he x z).2 ⟨y, hx, hy⟩⟩

theorem noShort (N : NFU M) {r : M} (hr : Well N.toLanguage r) :
    ¬ Short N.toLanguage r r := by
  rintro ⟨b, f, hb, hf, hfull, hbelow⟩
  obtain ⟨g, hg, hG⟩ := identity N hr
  obtain ⟨c, hc⟩ := hfull b hb
  have he := agree N hr hr hf hg hc ((hG b b).2 ⟨hb, rfl⟩)
  subst c
  exact ((hbelow b).1 ⟨b, hc⟩).2 rfl

theorem shortPush (N : NFU M) {r s t g : M}
    (h : Short N.toLanguage r s) (hg : Match N.toLanguage s t g) (hgL : Full N.toLanguage s g) :
    Short N.toLanguage r t := by
  obtain ⟨b, f, hb, hf, hfL, hfR⟩ := h
  obtain ⟨c, hc⟩ := hgL b hb
  obtain ⟨k, hk, he⟩ := compose N hf hg
  refine ⟨c, k, (hg.1 b c hc).2, hk, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy⟩ := hfL x hx
    obtain ⟨z, hz⟩ := hgL y (hf.1 x y hy).2
    exact ⟨z, (he x z).2 ⟨y, hy, hz⟩⟩
  · intro z
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨y, hxy, hyz⟩ := (he x z).1 hx
      have hlt := (hfR y).1 ⟨x, hxy⟩
      obtain ⟨heq, hle⟩ := hg.2.1 y z b c hyz hc
      exact ⟨hle.1 hlt.1, fun h => hlt.2 (heq.2 h)⟩
    · intro hz
      obtain ⟨y, hyz, hy⟩ := hg.2.2.2 b c z hc hz
      obtain ⟨x, hx⟩ := (hfR y).2 hy
      exact ⟨x, (he x z).2 ⟨y, hx, hyz⟩⟩

theorem isoShort (N : NFU M) {r s t : M}
    (h₁ : Iso N.toLanguage r s) (h₂ : Short N.toLanguage s t) : Short N.toLanguage r t := by
  obtain ⟨f, hf, hfL, hfR⟩ := h₁
  obtain ⟨b, g, hb, hg, hgL, hgR⟩ := h₂
  obtain ⟨k, hk, he⟩ := compose N hf hg
  refine ⟨b, k, hb, hk, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy⟩ := hfL x hx
    obtain ⟨z, hz⟩ := hgL y (hf.1 x y hy).2
    exact ⟨z, (he x z).2 ⟨y, hy, hz⟩⟩
  · intro z
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨y, _, hz⟩ := (he x z).1 hx
      exact (hgR z).1 ⟨y, hz⟩
    · intro hz
      obtain ⟨y, hy⟩ := (hgR z).2 hz
      obtain ⟨x, hx⟩ := hfR y (hg.1 y z hy).1
      exact ⟨x, (he x z).2 ⟨y, hx, hy⟩⟩

theorem shortOfMissing (N : NFU M) {r s f : M} (hs : Well N.toLanguage s)
    (hf : Match N.toLanguage r s f) (hfull : Full N.toLanguage r f)
    (h : ¬ Onto N.toLanguage s f) : Short N.toLanguage r s := by
  classical
  let L := N.toLanguage
  have hmissing : Def₁ L 0 (fun y => ∀ x, ¬ R L f x y) :=
    fun hy => Strat.all (n := 0) (.neg (sRel (.param f) .head (.tail hy)))
  unfold Onto at h
  push Not at h
  obtain ⟨y, hy, hY⟩ := h
  obtain ⟨b, hbF, hb, hbLeast⟩ :=
    leastDef N hs hmissing (p := fun b => ∀ a, ¬ R L f a b) ⟨y, hY, hy⟩
  refine ⟨b, f, hb, hf, hfull, fun z => ?_⟩
  constructor
  · rintro ⟨x, hx⟩
    apply lt_of_not_rel hs hb (hf.1 x z hx).2
    intro hbz
    by_cases he : b = z
    · subst z
      exact hbF x hx
    · obtain ⟨w, hw, _⟩ := hf.2.2.2 x z b hx ⟨hbz, he⟩
      exact hbF w hw
  · intro hz
    by_contra hn
    exact hz.2 (hs.2.2.1 z b hz.1
      (hbLeast z (fun x hx => hn ⟨x, hx⟩) (hs.1 z b hz.1).1))

theorem compare (N : NFU M) {r s : M} (hr : Well N.toLanguage r) (hs : Well N.toLanguage s) :
    Iso N.toLanguage r s ∨ Short N.toLanguage r s ∨ Short N.toLanguage s r := by
  classical
  obtain ⟨f, hf, _, h⟩ := maximal N hr hs
  by_cases hl : Full N.toLanguage r f
  · by_cases hr' : Onto N.toLanguage s f
    · exact Or.inl ⟨f, hf, hl, hr'⟩
    · exact Or.inr (Or.inl (shortOfMissing N hs hf hl hr'))
  · obtain ⟨g, hg, hG⟩ := flipMatch N hf
    have hgl : Full N.toLanguage s g := fun y hy =>
      Exists.imp (fun x h => (hG x y).2 h) (h.resolve_left hl y hy)
    have hgr : ¬ Onto N.toLanguage r g := fun h => hl (fun x hx =>
      Exists.imp (fun y h => (hG x y).1 h) (h x hx))
    exact Or.inr (Or.inr (shortOfMissing N hr hg hgl hgr))


def Cut (L : Lang M) (r a t : M) : Prop :=
  ∀ x y, R L t x y ↔ R L r x y ∧ Lt L r x a ∧ Lt L r y a

theorem sCut {Γ : List ℕ} {n : ℕ} {r a t : Env M Γ → M}
    (hr : Term L Γ (n + 3) r) (ha : Term L Γ n a) (ht : Term L Γ (n + 3) t) :
    Strat L Γ (fun e => Cut L (r e) (a e) (t e)) :=
  Strat.all (n := n) (Strat.all (n := n)
    (.iff (sRel (.tail (.tail ht)) (.tail .head) .head)
      (.and (sRel (.tail (.tail hr)) (.tail .head) .head)
        (.and (sLt (.tail (.tail hr)) (.tail .head) (.tail (.tail ha)))
          (sLt (.tail (.tail hr)) .head (.tail (.tail ha)))))))

theorem cutDom {r a t : M} (hr : Well L r) (ht : Cut L r a t) (x : M) :
    Dom L t x ↔ Lt L r x a :=
  ⟨fun h => ((ht x x).1 h).2.1, fun h => (ht x x).2 ⟨(hr.1 x a h.1).1, h, h⟩⟩

theorem cutExists (N : NFU M) {r : M} (hr : Well N.toLanguage r) (a : M) :
    ∃ t, Well N.toLanguage t ∧ Cut N.toLanguage r a t := by
  let L := N.toLanguage
  let p := fun x y => x = y ∧ Lt L r x a
  have hp : Def₂ L 0 0 p :=
    fun hx hy => .and (.eq hx hy) (sLt (.param r) hx (.param a))
  obtain ⟨t, _, ht, ht', _⟩ := pull N hp hr
    (by intro x y z h h'; exact h.1.symm.trans h'.1)
    (by intro x y z h h'; exact h.1.trans h'.1.symm)
    (fun x y h => h.1 ▸ (hr.1 x a h.2.1).1)
  refine ⟨t, ht, fun x y => ?_⟩
  constructor
  · intro h
    obtain ⟨w, z, ⟨rfl, hw⟩, ⟨rfl, hz⟩, h⟩ := (ht' x y).1 h
    exact ⟨h, hw, hz⟩
  · rintro ⟨h, hx, hy⟩
    exact (ht' x y).2 ⟨x, y, ⟨rfl, hx⟩, ⟨rfl, hy⟩, h⟩

theorem cutShort (N : NFU M) {r a t : M} (hr : Well N.toLanguage r)
    (ha : Dom N.toLanguage r a) (ht : Cut N.toLanguage r a t) : Short N.toLanguage t r := by
  let L := N.toLanguage
  obtain ⟨f, _, hf⟩ := makeRel N (n := 0) (p := fun x y => x = y ∧ Lt L r x a)
    (fun hx hy => .and (.eq hx hy) (sLt (.param r) hx (.param a)))
  refine ⟨a, f, ha, matchOf ?_ ?_ ?_ ?_, ?_, ?_⟩
  · intro x y h
    obtain ⟨he, hlt⟩ := (hf x y).1 h
    subst y
    exact ⟨(cutDom hr ht x).2 hlt, (hr.1 x a hlt.1).1⟩
  · intro x y w z h h'
    obtain ⟨he, hx⟩ := (hf x y).1 h
    obtain ⟨he', hw⟩ := (hf w z).1 h'
    subst y
    subst z
    exact ⟨Iff.rfl, (ht x w).trans
      ⟨fun h => h.1, fun h => ⟨h, hx, hw⟩⟩⟩
  · intro x y w _ hw
    exact ⟨w, (hf w w).2 ⟨rfl, ((ht w x).1 hw.1).2.1⟩⟩
  · intro x y z h hz
    obtain ⟨he, hlt⟩ := (hf x y).1 h
    subst y
    exact ⟨z, (hf z z).2 ⟨rfl, lt_trans hr hz hlt⟩⟩
  · exact fun x hx => ⟨x, (hf x x).2 ⟨rfl, (cutDom hr ht x).1 hx⟩⟩
  · intro y
    exact ⟨fun ⟨x, hx⟩ => by
      obtain ⟨he, h⟩ := (hf x y).1 hx
      exact he ▸ h,
      fun h => ⟨y, (hf y y).2 ⟨rfl, h⟩⟩⟩

theorem isoCut (N : NFU M) {r s t a f : M} (hs : Well N.toLanguage s)
    (ht : Cut N.toLanguage s a t) (hf : Match N.toLanguage r s f)
    (hfL : Full N.toLanguage r f) (hfR : RangeBelow N.toLanguage s f a) :
    Iso N.toLanguage r t := by
  have dst (x y : M) (h : R N.toLanguage f x y) : Dom N.toLanguage t y :=
    (cutDom hs ht y).2 ((hfR y).1 ⟨x, h⟩)
  have surj : Onto N.toLanguage t f := fun y hy => (hfR y).2 ((cutDom hs ht y).1 hy)
  refine ⟨f, matchOf ?_ ?_ ?_ ?_, hfL, surj⟩
  · exact fun x y h => ⟨(hf.1 x y h).1, dst x y h⟩
  · intro x y w z h h'
    obtain ⟨he, hle⟩ := hf.2.1 x y w z h h'
    exact ⟨he, hle.trans ⟨fun h => (ht y z).2 ⟨h, (hfR y).1 ⟨x, ‹R N.toLanguage f x y›⟩,
      (hfR z).1 ⟨w, h'⟩⟩, fun h => ((ht y z).1 h).1⟩⟩
  · intro x y w h hw
    obtain ⟨z, hz, _⟩ := hf.2.2.1 x y w h hw
    exact ⟨z, hz⟩
  · intro x y z _ hz
    exact surj z ((cutDom hs ht z).2 ((ht z y).1 hz.1).2.1)

theorem isoOfSame (N : NFU M) {r s : M} (hr : Well N.toLanguage r)
    (h : ∀ x y, R N.toLanguage r x y ↔ R N.toLanguage s x y) : Iso N.toLanguage r s := by
  have hd (x : M) : Dom N.toLanguage r x ↔ Dom N.toLanguage s x := h x x
  have hl (x y : M) : Lt N.toLanguage r x y ↔ Lt N.toLanguage s x y :=
    and_congr (h x y) Iff.rfl
  obtain ⟨f, hf, he⟩ := identity N hr
  refine ⟨f, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact fun x y h => ⟨(hf.1 x y h).1, (hd y).1 (hf.1 x y h).2⟩
  · intro x y a b h₁ h₂
    obtain ⟨he', hle⟩ := hf.2.1 x y a b h₁ h₂
    exact ⟨he', hle.trans (h y b)⟩
  · exact fun x y a h hlt => Exists.imp (fun b hb => ⟨hb.1, (hl b y).1 hb.2⟩) (hf.2.2.1 x y a h hlt)
  · exact fun x y b h hlt => hf.2.2.2 x y b h ((hl b y).2 hlt)
  · exact fun x hx => ⟨x, (he x x).2 ⟨hx, rfl⟩⟩
  · exact fun y hy => ⟨y, (he y y).2 ⟨(hd y).2 hy, rfl⟩⟩

/- An ordinal code is the internal set of well-order codes of one order type. -/
def Represents (L : Lang M) (r c : M) : Prop :=
  Well L r ∧ L.isSet c ∧ ∀ t, L.mem t c ↔ Well L t ∧ Iso L t r

def OrdObj (L : Lang M) (c : M) : Prop := ∃ r, Represents L r c

def OrdLt (L : Lang M) (a b : M) : Prop :=
  ∃ r s, Represents L r a ∧ Represents L s b ∧ Short L r s

def SegmentClass (L : Lang M) (r a c : M) : Prop :=
  ∃ t, Cut L r a t ∧ Represents L t c

theorem sRepresents {Γ : List ℕ} {n : ℕ} {r c : Env M Γ → M}
    (hr : Term L Γ (n + 3) r) (hc : Term L Γ (n + 4) c) :
    Strat L Γ (fun e => Represents L (r e) (c e)) :=
  .and (sWell hr) (.and (.isSet hc) (Strat.all (n := n + 3)
    (.iff (.mem .head (.tail hc)) (.and (sWell .head) (sIso .head (.tail hr))))))

theorem sOrdObj {Γ : List ℕ} {n : ℕ} {c : Env M Γ → M}
    (hc : Term L Γ (n + 4) c) : Strat L Γ (fun e => OrdObj L (c e)) :=
  Strat.ex (n := n + 3) (sRepresents .head (.tail hc))

theorem sOrdLt {Γ : List ℕ} {n : ℕ} {a b : Env M Γ → M}
    (ha : Term L Γ (n + 4) a) (hb : Term L Γ (n + 4) b) :
    Strat L Γ (fun e => OrdLt L (a e) (b e)) :=
  Strat.ex (n := n + 3) (Strat.ex (n := n + 3)
    (.and (sRepresents (.tail .head) (.tail (.tail ha)))
      (.and (sRepresents .head (.tail (.tail hb))) (sShort (.tail .head) .head))))

theorem sSegmentClass {Γ : List ℕ} {n : ℕ} {r a c : Env M Γ → M}
    (hr : Term L Γ (n + 3) r) (ha : Term L Γ n a) (hc : Term L Γ (n + 4) c) :
    Strat L Γ (fun e => SegmentClass L (r e) (a e) (c e)) :=
  Strat.ex (n := n + 3)
    (.and (sCut (.tail hr) (.tail ha) .head) (sRepresents .head (.tail hc)))

theorem classExists (N : NFU M) {r : M} (hr : Well N.toLanguage r) :
    ∃ c, Represents N.toLanguage r c := by
  let L := N.toLanguage
  obtain ⟨c, hc, hC⟩ := mkSet N (n := 3) (p := fun t => Well L t ∧ Iso L t r)
    (fun ht => .and (sWell ht) (sIso ht (.param r)))
  exact ⟨c, hr, hc, hC⟩

theorem classEq (N : NFU M) {r s c d : M} (hc : Represents N.toLanguage r c)
    (hd : Represents N.toLanguage s d) (h : Iso N.toLanguage r s) : c = d := by
  apply N.ext hc.2.1 hd.2.1
  intro t
  exact (hc.2.2 t).trans ((and_congr Iff.rfl
    ⟨fun ht => isoTrans N ht h, fun ht => isoTrans N ht (isoSymm N h)⟩).trans (hd.2.2 t).symm)

theorem isoOfClass (N : NFU M) {r s c : M} (hr : Represents N.toLanguage r c)
    (hs : Represents N.toLanguage s c) : Iso N.toLanguage r s :=
  ((hs.2.2 r).1 ((hr.2.2 r).2 ⟨hr.1, isoRefl N hr.1⟩)).2

theorem ordLt_iff (N : NFU M) {r s c d : M} (hc : Represents N.toLanguage r c)
    (hd : Represents N.toLanguage s d) : OrdLt N.toLanguage c d ↔ Short N.toLanguage r s := by
  constructor
  · rintro ⟨u, v, hu, hv, h⟩
    obtain ⟨g, hg, hgL, _⟩ := isoOfClass N hv hd
    exact shortPush N (isoShort N (isoOfClass N hc hu) h) hg hgL
  · exact fun h => ⟨r, s, hc, hd, h⟩

theorem ordLtIrrefl (N : NFU M) (c : M) : ¬ OrdLt N.toLanguage c c := by
  intro h
  have h' := h
  obtain ⟨r, _, hr, _, _⟩ := h'
  exact noShort N hr.1 ((ordLt_iff N hr hr).1 h)

theorem ordLtTrans (N : NFU M) {a b c : M}
    (hab : OrdLt N.toLanguage a b) (hbc : OrdLt N.toLanguage b c) : OrdLt N.toLanguage a c := by
  obtain ⟨r, s, hA, hB, hRS⟩ := hab
  have hbc' := hbc
  obtain ⟨_, t, _, hC, _⟩ := hbc'
  obtain ⟨_, g, _, hg, hgL, _⟩ := (ordLt_iff N hB hC).1 hbc
  exact (ordLt_iff N hA hC).2 (shortPush N hRS hg hgL)

theorem ordTotal (N : NFU M) {a b : M} (ha : OrdObj N.toLanguage a)
    (hb : OrdObj N.toLanguage b) : a = b ∨ OrdLt N.toLanguage a b ∨ OrdLt N.toLanguage b a := by
  obtain ⟨r, hr⟩ := ha
  obtain ⟨s, hs⟩ := hb
  rcases compare N hr.1 hs.1 with h | h | h
  · exact Or.inl (classEq N hr hs h)
  · exact Or.inr (Or.inl ((ordLt_iff N hr hs).2 h))
  · exact Or.inr (Or.inr ((ordLt_iff N hs hr).2 h))

theorem segmentExists (N : NFU M) {r : M} (hr : Well N.toLanguage r) (a : M) :
    ∃ c, SegmentClass N.toLanguage r a c := by
  obtain ⟨t, hw, ht⟩ := cutExists N hr a
  obtain ⟨c, hc⟩ := classExists N hw
  exact ⟨c, t, ht, hc⟩

theorem segmentUnique (N : NFU M) {r a c d : M}
    (hc : SegmentClass N.toLanguage r a c) (hd : SegmentClass N.toLanguage r a d) : c = d := by
  obtain ⟨t, ht, hc⟩ := hc
  obtain ⟨s, hs, hd⟩ := hd
  exact classEq N hc hd (isoOfSame N hc.1 (fun x y => (ht x y).trans (hs x y).symm))

theorem segmentOrder (N : NFU M) {r x y a b : M} (hr : Well N.toLanguage r)
    (h : Lt N.toLanguage r x y) (ha : SegmentClass N.toLanguage r x a)
    (hb : SegmentClass N.toLanguage r y b) : OrdLt N.toLanguage a b := by
  obtain ⟨t, ht, ha⟩ := ha
  obtain ⟨s, hs, hb⟩ := hb
  have nested : Cut N.toLanguage s x t := by
    intro v w
    constructor
    · intro hh
      obtain ⟨hle, hv, hw⟩ := (ht v w).1 hh
      have hv' := lt_trans hr hv h
      have hw' := lt_trans hr hw h
      exact ⟨(hs v w).2 ⟨hle, hv', hw'⟩,
        ⟨(hs v x).2 ⟨hv.1, hv', h⟩, hv.2⟩, ⟨(hs w x).2 ⟨hw.1, hw', h⟩, hw.2⟩⟩
    · rintro ⟨hh, hv, hw⟩
      exact (ht v w).2 ⟨((hs v w).1 hh).1, ⟨((hs v x).1 hv.1).1, hv.2⟩, ⟨((hs w x).1 hw.1).1, hw.2⟩⟩
  exact (ordLt_iff N ha hb).2 (cutShort N hb.1 ((cutDom hr hs x).2 h) nested)

theorem segmentBelow (N : NFU M) {r x a b : M} (hr : Represents N.toLanguage r b)
    (hx : Dom N.toLanguage r x) (ha : SegmentClass N.toLanguage r x a) : OrdLt N.toLanguage a b := by
  obtain ⟨t, ht, ha⟩ := ha
  exact (ordLt_iff N ha hr).2 (cutShort N hr.1 hx ht)

theorem belowSegment (N : NFU M) {r a b : M} (hr : Represents N.toLanguage r b)
    (h : OrdLt N.toLanguage a b) : ∃ x, Dom N.toLanguage r x ∧ SegmentClass N.toLanguage r x a := by
  have h' := h
  obtain ⟨s, _, hs, _, _⟩ := h'
  obtain ⟨x, f, hx, hf, hfL, hfR⟩ := (ordLt_iff N hs hr).1 h
  obtain ⟨t, ht, hcut⟩ := cutExists N hr.1 x
  have hist := isoCut N hr.1 hcut hf hfL hfR
  refine ⟨x, hx, t, hcut, ht, hs.2.1, fun u => ?_⟩
  exact (hs.2.2 u).trans (and_congr Iff.rfl
    ⟨fun h => isoTrans N h hist, fun h => isoTrans N h (isoSymm N hist)⟩)


def OrdLe (L : Lang M) (a b : M) : Prop :=
  (a = b ∧ OrdObj L a) ∨ OrdLt L a b

theorem ordLeEnds {a b : M} (h : OrdLe L a b) : OrdObj L a ∧ OrdObj L b := by
  rcases h with ⟨rfl, h⟩ | ⟨r, s, hr, hs, _⟩
  · exact ⟨h, h⟩
  · exact ⟨⟨r, hr⟩, ⟨s, hs⟩⟩

theorem ordLeTrans (N : NFU M) {a b c : M}
    (h₁ : OrdLe N.toLanguage a b) (h₂ : OrdLe N.toLanguage b c) : OrdLe N.toLanguage a c := by
  rcases h₁ with ⟨rfl, _⟩ | h₁
  · exact h₂
  rcases h₂ with ⟨rfl, _⟩ | h₂
  · exact Or.inr h₁
  · exact Or.inr (ordLtTrans N h₁ h₂)

theorem ordLtNe (N : NFU M) {a b : M} (h : OrdLt N.toLanguage a b) : a ≠ b :=
  fun he => ordLtIrrefl N b (he ▸ h)

theorem ordLeAnti (N : NFU M) {a b : M}
    (h₁ : OrdLe N.toLanguage a b) (h₂ : OrdLe N.toLanguage b a) : a = b := by
  rcases h₁ with h₁ | h₁
  · exact h₁.1
  rcases h₂ with h₂ | h₂
  · exact h₂.1.symm
  · exact (ordLtIrrefl N a (ordLtTrans N h₁ h₂)).elim

theorem segmentCompare (N : NFU M) {r x y a b : M} (hr : Well N.toLanguage r)
    (hx : Dom N.toLanguage r x) (hy : Dom N.toLanguage r y)
    (ha : SegmentClass N.toLanguage r x a) (hb : SegmentClass N.toLanguage r y b) :
    (x = y ↔ a = b) ∧ (R N.toLanguage r x y ↔ OrdLe N.toLanguage a b) := by
  classical
  have hObj : OrdObj N.toLanguage a := by
    obtain ⟨t, _, ht⟩ := ha
    exact ⟨t, ht⟩
  by_cases h : x = y
  · subst y
    have he := segmentUnique N ha hb
    exact ⟨iff_of_true rfl he, iff_of_true hx (Or.inl ⟨he, hObj⟩)⟩
  by_cases hxy : R N.toLanguage r x y
  · have hlt := segmentOrder N hr ⟨hxy, h⟩ ha hb
    exact ⟨iff_of_false h (ordLtNe N hlt), iff_of_true hxy (Or.inr hlt)⟩
  · have hlt := segmentOrder N hr (lt_of_not_rel hr hx hy hxy) hb ha
    exact ⟨iff_of_false h (Ne.symm (ordLtNe N hlt)), iff_of_false hxy
      (fun hle => ordLtNe N hlt (ordLeAnti N (Or.inr hlt) hle))⟩

theorem ordOrder (N : NFU M) :
    ∃ o, Well N.toLanguage o ∧ ∀ a b, R N.toLanguage o a b ↔ OrdLe N.toLanguage a b := by
  classical
  let L := N.toLanguage
  obtain ⟨o, _, hO⟩ := makeRel N (n := 4) (p := OrdLe L)
    (fun ha hb => .or (.and (.eq ha hb) (sOrdObj (n := 0) ha)) (sOrdLt (n := 0) ha hb))
  have hd (x : M) : Dom L o x ↔ OrdObj L x :=
    ⟨fun h => (ordLeEnds ((hO x x).1 h)).1, fun h => (hO x x).2 (Or.inl ⟨rfl, h⟩)⟩
  have total {a b : M} (ha : OrdObj L a) (hb : OrdObj L b) : OrdLe L a b ∨ OrdLe L b a := by
    rcases ordTotal N ha hb with h | h | h
    · exact Or.inl (Or.inl ⟨h, ha⟩)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr h)
  refine ⟨o, ⟨?_, ?_, ?_, ?_, ?_⟩, hO⟩
  · intro a b h
    obtain ⟨ha, hb⟩ := ordLeEnds ((hO a b).1 h)
    exact ⟨(hd a).2 ha, (hd b).2 hb⟩
  · exact fun a b c h₁ h₂ => (hO a c).2 (ordLeTrans N ((hO a b).1 h₁) ((hO b c).1 h₂))
  · exact fun a b h₁ h₂ => ordLeAnti N ((hO a b).1 h₁) ((hO b a).1 h₂)
  · exact fun a b ha hb => (total ((hd a).1 ha) ((hd b).1 hb)).imp (hO a b).2 (hO b a).2
  · intro S hS
    obtain ⟨b, hbS, hbD⟩ := hS
    obtain ⟨r, hr⟩ := (hd b).1 hbD
    by_cases hex : ∃ c, N.mem c S ∧ OrdLt L c b
    · obtain ⟨c, hcS, hcb⟩ := hex
      obtain ⟨x, hx, hc⟩ := belowSegment N hr hcb
      let p := fun x => ∃ c, SegmentClass L r x c ∧ N.mem c S
      have hp : Def₁ L 0 p := fun hx => Strat.ex (n := 4)
        (.and (sSegmentClass (.param r) (.tail hx) .head) (.mem .head (.param S)))
      obtain ⟨y, ⟨d, hdSeg, hdS⟩, hy, hmin⟩ := leastDef N hr.1 hp ⟨x, ⟨c, hc, hcS⟩, hx⟩
      have hdb := segmentBelow N hr hy hdSeg
      refine ⟨d, hdS, (hd d).2 (ordLeEnds (Or.inr hdb)).1, fun e heS heD => (hO d e).2 ?_⟩
      by_cases hlt : OrdLt L e b
      · obtain ⟨z, hz, heSeg⟩ := belowSegment N hr hlt
        exact (segmentCompare N hr.1 hy hz hdSeg heSeg).2.1 (hmin z ⟨e, heSeg, heS⟩ hz)
      · rcases ordTotal N ⟨r, hr⟩ ((hd e).1 heD) with h | h | h
        · exact h ▸ Or.inr hdb
        · exact Or.inr (ordLtTrans N hdb h)
        · exact (hlt h).elim
    · refine ⟨b, hbS, hbD, fun c hcS hcD => (hO b c).2 ?_⟩
      rcases ordTotal N ⟨r, hr⟩ ((hd c).1 hcD) with h | h | h
      · exact Or.inl ⟨h, ⟨r, hr⟩⟩
      · exact Or.inr h
      · exact (hex ⟨c, hcS, h⟩).elim

def upFour (L : Lang M) (x : M) : M :=
  L.singleton (L.singleton (L.singleton (L.singleton x)))

theorem tUpFour {Γ : List ℕ} {n : ℕ} {f : Env M Γ → M} (hf : Term L Γ n f) :
    Term L Γ (n + 4) (fun e => upFour L (f e)) :=
  .singleton (.singleton (.singleton (.singleton hf)))

theorem singletonInj (N : NFU M) : Function.Injective N.singleton := by
  intro a b h
  exact (N.singleton_mem b a).1 (h ▸ (N.singleton_mem a a).2 rfl)

theorem upFourInj (N : NFU M) : Function.Injective (upFour N.toLanguage) :=
  fun _ _ h => singletonInj N (singletonInj N (singletonInj N (singletonInj N h)))

/- With Kuratowski pairs, ordinal codes are four levels above ordered elements.
   An injection into fourth iterated singletons would identify the ordinal order
   with a proper initial segment of itself. -/
theorem noOrdinalInjection (N : NFU M) {o : M}
    (hw : Well N.toLanguage o) (hO : ∀ a b, R N.toLanguage o a b ↔ OrdLe N.toLanguage a b)
    {p : M → M → Prop} (hp : Def₂ N.toLanguage 4 4 p)
    (hfun : Functional p) (hinj : InjectiveRel p)
    (hends : ∀ a b, p a b → OrdObj N.toLanguage a ∧ ∃ x, upFour N.toLanguage x = b)
    (htotal : ∀ a, OrdObj N.toLanguage a → ∃ b, p a b) : False := by
  let L := N.toLanguage
  have hd (a : M) : Dom L o a ↔ OrdObj L a :=
    ⟨fun h => (ordLeEnds ((hO a a).1 h)).1, fun h => (hO a a).2 (Or.inl ⟨rfl, h⟩)⟩
  let q := fun x a => p a (upFour L x)
  have hq : Def₂ L 0 4 q := fun hx ha => hp ha (tUpFour hx)
  have hqFun : Functional q := by
    intro x a b ha hb
    exact hinj ha hb
  have hqInj : InjectiveRel q := by
    intro x y a hx hy
    exact upFourInj N (hfun hx hy)
  have hqOnto {a : M} (ha : Dom L o a) : ∃ x, q x a := by
    obtain ⟨b, hb⟩ := htotal a ((hd a).1 ha)
    obtain ⟨x, he⟩ := (hends a b hb).2
    refine ⟨x, ?_⟩
    change p a (upFour L x)
    exact he.symm ▸ hb
  obtain ⟨r, _, hr, hR, hrD⟩ := pull N hq hw hqFun hqInj
    (fun x a h => (hd a).2 (hends a (upFour L x) h).1)
  obtain ⟨top, hTop⟩ := classExists N hr
  let g := fun a b => ∃ x, q x a ∧ SegmentClass L r x b
  obtain ⟨f, _, hf⟩ := makeRel N (n := 4) (p := g) (fun ha hb => Strat.ex (n := 0)
    (.and (hq .head (.tail ha)) (sSegmentClass (.param r) .head (.tail hb))))
  have full : Full L o f := by
    intro a ha
    obtain ⟨x, hx⟩ := hqOnto ha
    obtain ⟨b, hb⟩ := segmentExists N hr x
    exact ⟨b, (hf a b).2 ⟨x, hx, hb⟩⟩
  have range (b : M) : (∃ a, R L f a b) ↔ OrdLt L b top := by
    constructor
    · rintro ⟨a, hab⟩
      obtain ⟨x, hx, hb⟩ := (hf a b).1 hab
      exact segmentBelow N hTop ((hrD x).2 ⟨a, hx⟩) hb
    · intro hb
      obtain ⟨x, hxD, hx⟩ := belowSegment N hTop hb
      obtain ⟨a, ha⟩ := (hrD x).1 hxD
      exact ⟨a, (hf a b).2 ⟨x, ha, hx⟩⟩
  have hlt (a b : M) : Lt L o a b ↔ OrdLt L a b := by
    constructor
    · rintro ⟨hle, hne⟩
      exact ((hO a b).1 hle).resolve_left (fun h => hne h.1)
    · exact fun h => ⟨(hO a b).2 (Or.inr h), ordLtNe N h⟩
  have hmatch : Match L o o f := by
    apply matchOf
    · intro a b hab
      obtain ⟨x, hx, _⟩ := (hf a b).1 hab
      exact ⟨(hd a).2 (hends a (upFour L x) hx).1,
        (hd b).2 (ordLeEnds (Or.inr ((range b).1 ⟨a, hab⟩))).1⟩
    · intro a b c d hab hcd
      obtain ⟨x, hx, hb⟩ := (hf a b).1 hab
      obtain ⟨y, hy, hdSeg⟩ := (hf c d).1 hcd
      obtain ⟨he, hle⟩ := segmentCompare N hr ((hrD x).2 ⟨a, hx⟩) ((hrD y).2 ⟨c, hy⟩) hb hdSeg
      refine ⟨(show a = c ↔ x = y from ⟨?_, ?_⟩).trans he, ?_⟩
      · intro h
        subst c
        exact hqInj hx hy
      · intro h
        subst y
        exact hqFun hx hy
      · refine (show R L o a c ↔ R L r x y from ⟨?_, ?_⟩).trans (hle.trans (hO b d).symm)
        · exact fun h => (hR x y).2 ⟨a, c, hx, hy, h⟩
        · intro h
          obtain ⟨a', c', ha', hc', h⟩ := (hR x y).1 h
          obtain rfl := hqFun hx ha'
          obtain rfl := hqFun hy hc'
          exact h
    · exact fun a _ c _ hc => full c (hw.1 c a hc.1).1
    · intro a b d hab hdb
      exact (range d).2 (ordLtTrans N ((hlt d b).1 hdb) ((range b).1 ⟨a, hab⟩))
  exact noShort N hw ⟨top, f, (hd top).2 ⟨r, hTop⟩, hmatch, full,
    fun b => (range b).trans (hlt b top).symm⟩


def Lifted (L : Lang M) (x : M) : Prop := ∃ u, upFour L u = x

theorem sLifted {Γ : List ℕ} {f : Env M Γ → M} (hf : Term L Γ 4 f) :
    Strat L Γ (fun e => Lifted L (f e)) :=
  Strat.ex (n := 0) (.eq (tUpFour .head) (.tail hf))

def Fiber (L : Lang M) (f star left right x y z : M) : Prop :=
  R L f (L.pair z star) (L.pair (L.pair x left) (L.pair y right))

theorem sFiber {Γ : List ℕ} {x y z : Env M Γ → M} {f star left right : M}
    (hx : Term L Γ 4 x) (hy : Term L Γ 4 y) (hz : Term L Γ 6 z) :
    Strat L Γ (fun e => Fiber L f star left right (x e) (y e) (z e)) :=
  sRel (.param f) (.pair hz (.param star)) (.pair (.pair hx (.param left)) (.pair hy (.param right)))

/- The squaring bijection partitions each row between the two sides of the sum.
   A row cannot land wholly on the left, by the ordinal obstruction. -/
theorem tarski (N : NFU M) (hs : Squaring N.toLanguage) :
    ∃ r, N.isSet r ∧ Well N.toLanguage r ∧ ∀ x, Dom N.toLanguage r x := by
  classical
  let L := N.toLanguage
  obtain ⟨o, ho, hO⟩ := ordOrder N
  have hd (c : M) : Dom L o c ↔ OrdObj L c :=
    ⟨fun h => (ordLeEnds ((hO c c).1 h)).1, fun h => (hO c c).2 (Or.inl ⟨rfl, h⟩)⟩
  obtain ⟨left, _, hLeft⟩ :=
    mkSet N (n := 0) (p := fun _ => False) (fun _ => .falsum)
  let right := N.singleton left
  have htag : left ≠ right := by
    intro he
    have hm : N.mem left right := (N.singleton_mem left left).2 rfl
    exact (hLeft left).1 (he.symm ▸ hm)
  let tagL := fun x => N.pair x left
  let tagR := fun y => N.pair y right
  let U := fun w => (∃ x, Lifted L x ∧ w = tagL x) ∨ (∃ y, OrdObj L y ∧ w = tagR y)
  have hUdef : Def₁ L 6 U := fun hw =>
    .or (Strat.ex (n := 4)
      (.and (sLifted .head) (.eq (.tail hw) (.pair .head (.param left)))))
      (Strat.ex (n := 4)
        (.and (sOrdObj (n := 0) .head) (.eq (.tail hw) (.pair .head (.param right)))))
  obtain ⟨s, hset, hU⟩ := mkSet N hUdef
  by_cases hfin : FiniteSet L s
  · obtain ⟨r, _, hr, hrD⟩ := finiteWell N hfin
    let p := fun x w => w = tagL (upFour L x)
    have hp : Def₂ L 0 6 p := fun hx hw => .eq hw (.pair (tUpFour hx) (.param left))
    have hfunc : Functional p := by
      intro x y z hy hz
      exact hy.trans hz.symm
    have hinj : InjectiveRel p := by
      intro x y z hx hy
      exact upFourInj N (pairInj N (hx.symm.trans hy)).1
    have hrange (x w : M) (h : p x w) : Dom L r w :=
      (hrD w).2 ((hU w).2 (Or.inl ⟨upFour L x, ⟨x, rfl⟩, h⟩))
    obtain ⟨t, ht, hW, _, hD⟩ := pull N hp hr hfunc hinj hrange
    exact ⟨t, ht, hW, fun x => (hD x).2 ⟨tagL (upFour L x), rfl⟩⟩
  let star := left
  obtain ⟨f, _, _, _, hsurj, hfunc, hinj⟩ := hs s hset hfin star
  let G := Fiber L f star left right
  have Ginj {x y z z' : M} (h : G x y z) (h' : G x y z') : z = z' :=
    (pairInj N (hinj _ _ _ h h')).1
  have Gfunc {x y x' y' z : M} (h : G x y z) (h' : G x' y' z) : x = x' ∧ y = y' := by
    obtain ⟨he₁, he₂⟩ := pairInj N (hfunc _ _ _ h h')
    exact ⟨(pairInj N he₁).1, (pairInj N he₂).1⟩
  have row {x : M} (hx : Lifted L x) : ∃ y c, OrdObj L y ∧ OrdObj L c ∧ G x y (tagR c) := by
    by_contra hn
    let p := fun y a => OrdObj L y ∧ Lifted L a ∧ G x y (tagL a)
    have hp : Def₂ L 4 4 p := fun hy ha =>
      .and (sOrdObj (n := 0) hy)
        (.and (sLifted ha) (sFiber (.param x) hy (.pair ha (.param left))))
    have hpFunc : Functional p := by
      intro y a b ha hb
      exact (pairInj N (Ginj ha.2.2 hb.2.2)).1
    have hpInj : InjectiveRel p := by
      intro y z a hy hz
      exact (Gfunc hy.2.2 hz.2.2).2
    have hpTotal (y : M) (hy : OrdObj L y) : ∃ a, p y a := by
      have hxU : N.mem (tagL x) s := (hU (tagL x)).2 (Or.inl ⟨x, hx, rfl⟩)
      have hyU : N.mem (tagR y) s := (hU (tagR y)).2 (Or.inr ⟨y, hy, rfl⟩)
      obtain ⟨_, ⟨z, hz, rfl⟩, h⟩ := hsurj (N.pair (tagL x) (tagR y))
        ⟨tagL x, tagR y, hxU, hyU, rfl⟩
      change G x y z at h
      rcases (hU z).1 hz with ⟨a, ha, hza⟩ | ⟨c, hc, hzc⟩
      · exact ⟨a, hy, ha, hza ▸ h⟩
      · exact (hn ⟨y, c, hy, hc, hzc ▸ h⟩).elim
    exact noOrdinalInjection N ho hO hp hpFunc hpInj (fun _ _ h => ⟨h.1, h.2.1⟩) hpTotal
  let Q := fun x c => OrdObj L c ∧ ∃ y, OrdObj L y ∧ G x y (tagR c)
  have hQ : Def₂ L 4 4 Q := fun hx hc =>
    .and (sOrdObj (n := 0) hc) (Strat.ex (n := 4)
      (.and (sOrdObj (n := 0) .head)
        (sFiber (.tail hx) .head (.pair (.tail hc) (.param right)))))
  let p := fun x c => Q (upFour L x) c ∧ ∀ d, Q (upFour L x) d → R L o c d
  have hp : Def₂ L 0 4 p := fun hx hc =>
    .and (hQ (tUpFour hx) hc) (Strat.all (n := 4)
      (.imp (hQ (tUpFour (.tail hx)) .head) (sRel (.param o) (.tail hc) .head)))
  have hpFunc : Functional p := by
    intro x c d hc hd'
    exact ho.2.2.1 c d (hc.2 d hd'.1) (hd'.2 c hc.1)
  have hpInj : InjectiveRel p := by
    intro x y c hx hy
    obtain ⟨_, a, _, ha⟩ := hx.1
    obtain ⟨_, b, _, hb⟩ := hy.1
    exact upFourInj N (Gfunc ha hb).1
  have hpRange (x c : M) (h : p x c) : Dom L o c := (hd c).2 h.1.1
  have hpTotal (x : M) : ∃ c, p x c := by
    obtain ⟨y, c, hy, hc, h⟩ := row (x := upFour L x) ⟨x, rfl⟩
    obtain ⟨d, hqd, _, hmin⟩ := leastDef N ho (hQ (Term.param (upFour L x)))
      (p := Q (upFour L x)) ⟨c, ⟨hc, y, hy, h⟩, (hd c).2 hc⟩
    exact ⟨d, hqd, fun e he => hmin e he ((hd e).2 he.1)⟩
  obtain ⟨r, hr, hrW, _, hrD⟩ := pull N hp ho hpFunc hpInj hpRange
  exact ⟨r, hr, hrW, fun x => (hrD x).2 (hpTotal x)⟩

end OMA.P_mo_426476

open OMA.S_mo_426476 OMA.P_mo_426476 in
theorem OMA.solution : type_of% @OMA.S_mo_426476.main := by
  intro M N hs a _
  let L := N.toLanguage
  obtain ⟨o, _, ho, hoD⟩ := tarski N hs
  let p := fun x y => N.mem x a ∧ x = y
  have hp : Def₂ L 0 0 p := fun hx hy => .and (.mem hx (.param a)) (.eq hx hy)
  have hfunc : Functional p := by
    intro x y z hy hz
    exact hy.2.symm.trans hz.2
  have hinj : InjectiveRel p := by
    intro x y z hx hy
    exact hx.2.trans hy.2.symm
  obtain ⟨r, hr, hW, _, hD⟩ := pull N hp ho hfunc hinj (fun _ y _ => hoD y)
  exact ⟨r, hr, hW, fun x => (hD x).trans ⟨fun ⟨_, h⟩ => h.1, fun h => ⟨x, h, rfl⟩⟩⟩
