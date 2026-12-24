import OMAStatements.S_mo_440173
namespace OMA.S_mo_440173
namespace NF
variable {M I J : Type} {r : Rel M} {u : Bool} {D : Ctx M I} {E : Ctx M J}
  {n l : ℤ} {x y p g : I → M}

def Good (r : Rel M) (v z : M) := Same r z v → z = v
def New (r : Rel M) (v g x y : M) := ∃ z, Good r v z ∧ Edge r g z y ∧ r x z
def Guard (r : Rel M) (u : Bool) (v g : M) :=
  (∀ a b, Same r a b → a = b ∨ (u = true ∧ Same r a v)) ∧ Shift r g ∧
  (u = false → ∀ a b, (¬ ∃ x, Edge r g x a) → (¬ ∃ x, Edge r g x b) → a = b)

theorem Var.w (h : Var D n x) : Var (Lift D l) n (fun i => x i.1) := by
  cases h with
  | var h => exact .var (Lift.old h)
  | const a => exact .const a

theorem Var.re (h : Var D n x) (f : J → I) (k : ℤ)
    (hf : ∀ n x, D n x → Var E (n+k) (fun j => x (f j))) :
    Var E (n+k) (fun j => x (f j)) := by
  cases h with
  | var h => exact hf _ _ h
  | const a => exact .const a

theorem liftRe (f : J → I) (k : ℤ)
    (hf : ∀ n x, D n x → Var E (n+k) (fun j => x (f j))) :
    ∀ m x, Lift D n m x → Var (Lift E (n+k)) (m+k) (fun j => x (f j.1, j.2)) := by
  intro m x h
  cases h with
  | here => exact .var Lift.here
  | old h => exact (hf _ _ h).w

theorem substForm {p : I → Prop} (hp : Form r D p) (f : J → I) (k : ℤ)
    (hf : ∀ n x, D n x → Var E (n+k) (fun j => x (f j))) : Form r E (fun j => p (f j)) := by
  induction hp generalizing J with
  | eq a b => exact .eq (a.re f k hf) (b.re f k hf)
  | @mem I D n x y a b =>
    have t := b.re f k hf
    rw [add_right_comm n 1 k] at t
    exact .mem (a.re f k hf) t
  | neg _ ih => exact .neg (ih f hf)
  | and _ _ a b => exact .and (a f hf) (b f hf)
  | or _ _ a b => exact .or (a f hf) (b f hf)
  | imp _ _ a b => exact .imp (a f hf) (b f hf)
  | iff _ _ a b => exact .iff (a f hf) (b f hf)
  | ex n _ ih => exact .ex (n+k) (ih (fun j : J × M => (f j.1, j.2)) (liftRe f k hf))
  | all n _ ih => exact .all (n+k) (ih (fun j : J × M => (f j.1, j.2)) (liftRe f k hf))

theorem fDuo (a : Var D n x) (b : Var D n y) (c : Var D (n+1) p) :
    Form r D (fun i => Duo r (x i) (y i) (p i)) :=
  .all n (.iff (.mem (.var Lift.here) c.w) (.or (.eq (.var Lift.here) a.w) (.eq (.var Lift.here) b.w)))

theorem fPair (a : Var D n x) (b : Var D n y) (c : Var D (n+2) p) :
    Form r D (fun i => Pair r (x i) (y i) (p i)) :=
  .ex (n+1) (.ex (n+1) (.and (fDuo a.w.w a.w.w (.var (Lift.old Lift.here)))
    (.and (fDuo a.w.w b.w.w (.var Lift.here)) (fDuo (.var (Lift.old Lift.here)) (.var Lift.here) (by rw [show n+1+1 = n+2 by omega]; exact c.w.w)))))

theorem fEdge (c : Var D (n+3) g) (a : Var D n x) (b : Var D n y) :
    Form r D (fun i => Edge r (g i) (x i) (y i)) :=
  .ex (n+2) (.and (fPair a.w b.w (.var Lift.here)) (.mem (.var Lift.here) (by rw [show n+2+1 = n+3 by omega]; exact c.w)))

theorem fNew (v g : M) (a : Var D n x) (b : Var D (n+1) y) :
    Form r D (fun i => New r v g (x i) (y i)) :=
  .ex (n+1) (.and (.imp (.all n (.iff (.mem (.var Lift.here) (.var (Lift.old Lift.here)))
    (.mem (.var Lift.here) (.const v)))) (.eq (.var Lift.here) (.const v)))
    (.and (fEdge (.const g) (.var Lift.here) b.w) (.mem a.w (.var Lift.here))))

theorem translate (v g : M) {p : I → Prop} (h : Form (New r v g) D p) : Form r D p := by
  induction h with
  | eq a b => exact .eq a b
  | mem a b => exact fNew v g a b
  | neg _ a => exact .neg a
  | and _ _ a b => exact .and a b
  | or _ _ a b => exact .or a b
  | imp _ _ a b => exact .imp a b
  | iff _ _ a b => exact .iff a b
  | ex n _ a => exact .ex n a
  | all n _ a => exact .all n a
end NF
namespace NF
variable {M : Type} {r t : Rel M} {u : Bool}

-- Recover both coordinates from the intersection and union, even if there
-- are several objects representing the same nonempty extension.
private theorem pairMeet {x y p : M} (h : Pair r x y p) (z : M) :
    (∀ a, r a p → r z a) ↔ z = x := by
  obtain ⟨a,b,ha,hb,hp⟩ := h
  constructor
  · intro hz
    exact or_self_iff.mp ((ha z).mp (hz a ((hp a).mpr (.inl rfl))))
  · intro hz c hc
    rcases (hp c).mp hc with hca | hcb
    · rw [hca]
      exact (ha z).mpr (.inl hz)
    · rw [hcb]
      exact (hb z).mpr (.inl hz)

private theorem pairJoin {x y p : M} (h : Pair r x y p) (z : M) :
    (∃ a, r a p ∧ r z a) ↔ z = x ∨ z = y := by
  obtain ⟨a,b,ha,hb,hp⟩ := h
  constructor
  · rintro ⟨c,hc,hz⟩
    rcases (hp c).mp hc with hca | hcb
    · rw [hca] at hz
      exact .inl (or_self_iff.mp ((ha z).mp hz))
    · rw [hcb] at hz
      exact (hb z).mp hz
  · exact fun hz => ⟨b, (hp b).mpr (.inr rfl), (hb z).mpr hz⟩

theorem pairInj {x y a b p : M} (h : Pair r x y p) (k : Pair r a b p) :
    x = a ∧ y = b := by
  have hx := (pairMeet k x).mp ((pairMeet h x).mpr rfl)
  subst a
  refine ⟨rfl, ?_⟩
  have hy := (pairJoin k y).mp ((pairJoin h y).mpr (.inr rfl))
  have hb := (pairJoin h b).mp ((pairJoin k b).mpr (.inr rfl))
  exact hy.elim (fun e => hb.elim (fun f => e.trans f.symm) Eq.symm) id

-- The graph can be defined in a different membership relation from the
-- one in which its coordinate predicate was given.
private theorem encodeIn
    (comp : ∀ q : M → Prop, Form r (One M) (fun i => q i.2) → (∃ x, q x) → Rep t q)
    (tr : ∀ {I : Type} {D : Ctx M I} {q : I → Prop}, Form t D q → Form r D q)
    (p : Rel M) (hp : Form r (Lift (One M) 0) (fun i => p i.1.2 i.2))
    (hne : ∃ x y, p x y) : ∃ g, ∀ x y, Edge t g x y ↔ p x y := by
  have duo : ∀ x y, ∃ a, Duo t x y a := by
    intro x y
    refine comp (fun z => z = x ∨ z = y) ?_ ⟨x, .inl rfl⟩
    exact Form.or (Form.eq (n := 0) (.var Lift.here) (.const x))
      (Form.eq (n := 0) (.var Lift.here) (.const y))
  have pair : ∀ x y, ∃ a, Pair t x y a := by
    intro x y
    obtain ⟨a,ha⟩ := duo x x
    obtain ⟨b,hb⟩ := duo x y
    obtain ⟨c,hc⟩ := duo a b
    exact ⟨c,a,b,ha,hb,hc⟩
  let q := fun z => ∃ x y, p x y ∧ Pair t x y z
  have hq : Form r (One M) (fun i => q i.2) := by
    refine Form.ex (q := fun (i : Unit × M) x => ∃ y, p x y ∧ Pair t x y i.2) (-2) ?_
    refine Form.ex (q := fun (i : (Unit × M) × M) y => p i.2 y ∧ Pair t i.2 y i.1.2) (-2) ?_
    refine Form.and ?_ (tr (fPair (D := Lift (Lift (One M) (-2)) (-2))
      (n := -2) (.var (Lift.old Lift.here)) (.var Lift.here)
      (.var (Lift.old (Lift.old Lift.here)))))
    refine substForm hp (fun i : ((Unit × M) × M) × M => (((), i.1.2), i.2)) (-2) ?_
    intro n x hx
    cases hx with
    | here => exact .var Lift.here
    | old h =>
      cases h with
      | here => exact .var (Lift.old Lift.here)
      | old he => exact False.elim he
  have hqne : ∃ z, q z := by
    obtain ⟨x,y,hxy⟩ := hne
    obtain ⟨z,hz⟩ := pair x y
    exact ⟨z,x,y,hxy,hz⟩
  obtain ⟨g,hg⟩ := comp q hq hqne
  refine ⟨g, fun x y => ?_⟩
  constructor
  · rintro ⟨z,hz,hzg⟩
    obtain ⟨a,b,hab,ht⟩ := (hg z).mp hzg
    obtain ⟨rfl,rfl⟩ := pairInj hz ht
    exact hab
  · intro hxy
    obtain ⟨z,hz⟩ := pair x y
    exact ⟨z,hz,(hg z).mpr ⟨x,y,hxy,hz⟩⟩

theorem encode (h : Minus r u) (p : Rel M)
    (hp : Form r (Lift (One M) 0) (fun i => p i.1.2 i.2))
    (hne : ∃ x y, p x y) : ∃ g, ∀ x y, Edge r g x y ↔ p x y :=
  encodeIn h.comp (fun hq => hq) p hp hne

theorem newInf (h : Minus r u) {v g : M} (hg : Guard r u v g) :
    ∃ k, Shift (New r v g) k := by
  obtain ⟨f,hf,hm,he⟩ := hg.2.1
  have comp : ∀ q : M → Prop, Form r (One M) (fun i => q i.2) →
      (∃ x, q x) → Rep (New r v g) q := by
    intro q hq hne
    obtain ⟨a,ha⟩ := h.comp q hq hne
    have hex : ∃ b, Good r v b ∧ ∀ x, r x b ↔ q x := by
      by_cases hv : Same r a v
      · exact ⟨v, fun _ => rfl, fun x => (hv x).symm.trans (ha x)⟩
      · exact ⟨a, fun e => (hv e).elim, ha⟩
    obtain ⟨b,hb,hbq⟩ := hex
    refine ⟨f b, fun x => ⟨?_, ?_⟩⟩
    · rintro ⟨c,_,hc,hxc⟩
      have hcb := hf ((he c (f b)).mp hc)
      rw [hcb] at hxc
      exact (hbq x).mp hxc
    · exact fun hx => ⟨b,hb,(he b (f b)).mpr rfl,(hbq x).mpr hx⟩
  have hp : Form r (Lift (One M) 0) (fun i => Edge r g i.1.2 i.2) :=
    fEdge (n := 0) (.const g) (.var (Lift.old Lift.here)) (.var Lift.here)
  obtain ⟨k,hk⟩ := encodeIn comp (translate v g) (Edge r g) hp
    ⟨v,f v,(he v (f v)).mpr rfl⟩
  exact ⟨k,f,hf,hm,fun x y => (hk x y).trans (he x y)⟩
end NF
namespace NF

-- Restrict the shift to the least internally represented closed set through
-- a missed point. This yields exactly one empty extension in the NF case.
theorem oneGap {A : Type} {r : Rel A} (h : Minus r false) (inf : ∃ g, Shift r g) :
    ∃ g, Shift r g ∧ ∀ a b, (¬ ∃ x, Edge r g x a) → (¬ ∃ x, Edge r g x b) → a = b := by
  classical
  obtain ⟨g,f,hf,⟨b,hb⟩,he⟩ := inf
  let q := fun z => ∀ s, r b s → (∀ x y, r x s → Edge r g x y → r y s) → r z s
  have hq : Form r (One A) (fun i => q i.2) := by
    unfold q
    refine .all 1 (.imp (.mem (n := 0) (.const b) (.var Lift.here)) (.imp ?_
      (.mem (.var (Lift.old Lift.here)) (.var Lift.here))))
    refine .all 0 (.all 0 (.imp (.mem (.var (Lift.old Lift.here)) (.var (Lift.old (Lift.old Lift.here))))
      (.imp (fEdge (n := 0) (.const g) (.var (Lift.old Lift.here)) (.var Lift.here))
        (.mem (.var Lift.here) (.var (Lift.old (Lift.old Lift.here)))))))
  obtain ⟨o,ho⟩ := h.comp q hq ⟨b,fun _ hs _ => hs⟩
  have bo : r b o := (ho b).mpr (fun _ hs _ => hs)
  have step : ∀ x y, r x o → Edge r g x y → r y o := by
    intro x y hx hxy
    exact (ho y).mpr (fun s hs hc => hc x y ((ho x).mp hx s hs hc) hxy)
  have closed (x : A) (hx : r x o) : r (f x) o :=
    step x (f x) hx ((he x _).mpr rfl)
  let d := fun z => z = b ∨ ∃ x, r x o ∧ Edge r g x z
  have hd : Form r (One A) (fun i => d i.2) := by
    unfold d
    exact .or (.eq (.var Lift.here) (.const b))
      (.ex 0 (.and (.mem (.var Lift.here) (.const o))
        (fEdge (n := 0) (.const g) (.var Lift.here) (.var (Lift.old Lift.here)))))
  obtain ⟨s,hs⟩ := h.comp d hd ⟨b,.inl rfl⟩
  have decomp (z : A) (hz : r z o) : d z := by
    apply (hs z).mp
    apply (ho z).mp hz s ((hs b).mpr (.inl rfl))
    intro x y hx hxy
    refine (hs y).mpr (.inr ⟨x,?_,hxy⟩)
    rcases (hs x).mp hx with rfl | ⟨a,ha,hax⟩
    · exact bo
    · exact step a x ha hax
  let j := fun x => if r x o then f x else x
  have inj : Function.Injective j := by
    intro x y e
    unfold j at e
    by_cases hx : r x o
    · rw [if_pos hx] at e
      by_cases hy : r y o
      · rw [if_pos hy] at e
        exact hf e
      · rw [if_neg hy] at e
        exact (hy (e ▸ closed x hx)).elim
    · rw [if_neg hx] at e
      by_cases hy : r y o
      · rw [if_pos hy] at e
        exact (hx (e.symm ▸ closed y hy)).elim
      · rw [if_neg hy] at e
        exact e
  have miss (x : A) : j x ≠ b := by
    unfold j
    split
    · exact hb x
    · rename_i hx
      exact fun e => hx (e.symm ▸ bo)
  let p := fun x y => (r x o ∧ Edge r g x y) ∨ (¬r x o ∧ x = y)
  have hp : Form r (Lift (One A) 0) (fun i => p i.1.2 i.2) := by
    unfold p
    exact .or (.and (.mem (.var (Lift.old Lift.here)) (.const o))
      (fEdge (n := 0) (.const g) (.var (Lift.old Lift.here)) (.var Lift.here)))
      (.and (.neg (.mem (.var (Lift.old Lift.here)) (.const o))) (.eq (.var (Lift.old Lift.here)) (.var Lift.here)))
  obtain ⟨k,hk⟩ := encode h p hp ⟨b,f b,.inl ⟨bo,(he b _).mpr rfl⟩⟩
  have ek (x y : A) : Edge r k x y ↔ j x = y := by
    rw [hk]
    by_cases hx : r x o <;> simp [p,j,hx,he]
  have only (a : A) (ha : ¬ ∃ x, Edge r k x a) : a = b := by
    by_cases hao : r a o
    · rcases decomp a hao with e | ⟨x,hx,hxa⟩
      · exact e
      · exact (ha ⟨x,(hk x a).mpr (.inl ⟨hx,hxa⟩)⟩).elim
    · exact (ha ⟨a,(hk a a).mpr (.inr ⟨hao,rfl⟩)⟩).elim
  exact ⟨k,⟨j,inj,⟨b,miss⟩,ek⟩,fun x y hx hy => (only x hx).trans (only y hy).symm⟩

end NF
namespace NF
variable {M I : Type} {r : Rel M} {D : Ctx M I} {n : ℤ} {x y : I → M}
  {a b c d t v g : M}

def Tiny (r : Rel M) (a : M) := ∃ x, Duo r x x a
def Up (r : Rel M) (a t : M) := ∀ s, r s t ↔ ∃ x, r x a ∧ Duo r x x s
def Pow (r : Rel M) (a p : M) := ∀ s, r s p ↔ ∀ x, r x s → r x a
def Below (r : Rel M) (a b : M) := ∃ g, ∀ x, r x a → ∃ y, r y b ∧ Edge r g x y ∧
  (∀ z, Edge r g x z → z = y) ∧ (∀ z, Edge r g z y → z = x)
def EqSize (r : Rel M) (a b : M) := Below r a b ∧ Below r b a
abbrev Bin (r : Rel M) (p : Rel M) := Form r (Lift (One M) 0) (fun i => p i.1.2 i.2)
abbrev Un (r : Rel M) (p : M → Prop) := Form r (One M) (fun i => p i.2)
def Emb (r : Rel M) (a b : M) (f : M → M) :=
  (∀ x, r x a → r (f x) b) ∧ (∀ x y, r x a → r y a → f x = f y → x = y) ∧
  ∃ p, Bin r p ∧ ∀ x, r x a → ∀ y, p x y ↔ f x = y

theorem fTiny (hx : Var D n x) : Form r D (fun i => Tiny r (x i)) := by
  have h : Var D (n-1+1) x := by simpa using hx
  exact .ex (n-1) (fDuo (.var Lift.here) (.var Lift.here) h.w)

theorem fUp (hx : Var D n x) (hy : Var D (n+1) y) :
    Form r D (fun i => Up r (x i) (y i)) := by
  have h : Var D (n-1+1) x := by simpa using hx
  exact .all n (.iff (.mem (.var Lift.here) hy.w) (.ex (n-1)
    (.and (.mem (.var Lift.here) h.w.w) (fDuo (.var Lift.here) (.var Lift.here)
      (by rw [sub_add_cancel]; exact .var (Lift.old Lift.here))))))

theorem fPow (hx : Var D n x) (hy : Var D (n+1) y) :
    Form r D (fun i => Pow r (x i) (y i)) := by
  have h : Var D (n-1+1) x := by simpa using hx
  exact .all n (.iff (.mem (.var Lift.here) hy.w) (.all (n-1)
    (.imp (.mem (.var Lift.here) (by rw [sub_add_cancel]; exact .var (Lift.old Lift.here)))
      (.mem (.var Lift.here) h.w.w))))

theorem fBelow (hx : Var D n x) (hy : Var D n y) :
    Form r D (fun i => Below r (x i) (y i)) := by
  have h : Var D (n-1+1) x := by simpa using hx
  have k : Var D (n-1+1) y := by simpa using hy
  refine .ex (n-1+3) (.all (n-1) (.imp (.mem (.var Lift.here) h.w.w)
    (.ex (n-1) (.and (.mem (.var Lift.here) k.w.w.w) (.and ?_ (.and ?_ ?_))))))
  · exact fEdge (n := n-1) (.var (Lift.old (Lift.old Lift.here))) (.var (Lift.old Lift.here)) (.var Lift.here)
  · exact .all (n-1) (.imp (fEdge (n := n-1) (.var (Lift.old (Lift.old (Lift.old Lift.here))))
      (.var (Lift.old (Lift.old Lift.here))) (.var Lift.here)) (.eq (.var Lift.here) (.var (Lift.old Lift.here))))
  · exact .all (n-1) (.imp (fEdge (n := n-1) (.var (Lift.old (Lift.old (Lift.old Lift.here))))
      (.var Lift.here) (.var (Lift.old Lift.here))) (.eq (.var Lift.here) (.var (Lift.old (Lift.old Lift.here)))))

theorem fEqSize (hx : Var D n x) (hy : Var D n y) :
    Form r D (fun i => EqSize r (x i) (y i)) := .and (fBelow hx hy) (fBelow hy hx)

theorem binAt {p : Rel M} (hp : Bin r p) (hx : Var D n x) (hy : Var D n y) :
    Form r D (fun i => p (x i) (y i)) := by
  refine substForm hp (fun i : I => (((),x i), y i)) n ?_
  intro m z hz
  cases hz with
  | here => simpa using hy
  | old h =>
    cases h with
    | here => simpa using hx
    | old h => exact False.elim h

theorem unAt {p : M → Prop} (hp : Un r p) (hx : Var D n x) :
    Form r D (fun i => p (x i)) := by
  refine substForm hp (fun i : I => ((),x i)) n ?_
  intro m z hz
  cases hz with
  | here => simpa using hx
  | old h => exact False.elim h

theorem toEmb (ab : Below r a b) : ∃ f, Emb r a b f := by
  obtain ⟨g,h⟩ := ab
  have : Nonempty M := ⟨a⟩
  choose! f hf using h
  refine ⟨f, fun x hx => (hf x hx).1, ?_, Edge r g,
    fEdge (n := 0) (.const _) (.var (Lift.old Lift.here)) (.var Lift.here), ?_⟩
  · intro x y hx hy e
    exact (hf y hy).2.2.2 x (e ▸ (hf x hx).2.1)
  · intro x hx y
    exact ⟨fun e => ((hf x hx).2.2.1 y e).symm, fun e => e ▸ (hf x hx).2.1⟩

variable (h : Minus r false) {f : M → M}
include h

theorem ofEmb (e : Emb r a b f) : Below r a b := by
  obtain ⟨m,j,p,hp,he⟩ := e
  obtain ⟨x,hx⟩ := h.inhabited a
  obtain ⟨g,hg⟩ := encode h (fun x y => r x a ∧ p x y)
    (.and (.mem (.var (Lift.old Lift.here)) (.const _)) hp) ⟨x,f x,hx,(he x hx _).mpr rfl⟩
  refine ⟨g,fun z hz => ⟨f z,m z hz,(hg _ _).mpr ⟨hz,(he z hz _).mpr rfl⟩,?_,?_⟩⟩
  · exact fun y hy => ((he z hz y).mp ((hg _ _).mp hy).2).symm
  · intro y hy
    obtain ⟨hy,ey⟩ := (hg _ _).mp hy
    exact j _ _ hy hz ((he y hy _).mp ey)

theorem ext0 (e : Same r a b) : a = b := by
  obtain ⟨v,k⟩ := h.ext
  exact (k a b e).resolve_right (fun z => Bool.false_ne_true z.1)

theorem duo0 (a b : M) : ∃ s, Duo r a b s :=
  h.comp (fun z => z = a ∨ z = b) (.or (.eq (.var Lift.here) (.const _))
    (.eq (.var Lift.here) (.const _))) ⟨a,.inl rfl⟩

theorem sub0 (e : ∀ x, r x a → r x b) : Below r a b :=
  ofEmb h (f := id) ⟨e,fun _ _ _ _ e => e,Eq,.eq (.var (Lift.old Lift.here)) (.var Lift.here),fun _ _ _ => Iff.rfl⟩
theorem refl0 (a : M) : Below r a a := sub0 h fun _ => id

omit h in
theorem compEmb {k : M → M} (e : Emb r a b f) (d : Emb r b c k) : Emb r a c (k ∘ f) := by
  obtain ⟨m,j,p,hp,he⟩ := e
  obtain ⟨l,i,q,hq,hd⟩ := d
  refine ⟨fun x hx => l _ (m x hx),fun x y hx hy z => j _ _ hx hy (i _ _ (m _ hx) (m _ hy) z),
    fun x z => ∃ y, p x y ∧ q y z, .ex 0 (.and
      (binAt hp (.var (Lift.old (Lift.old Lift.here))) (.var Lift.here))
      (binAt hq (.var Lift.here) (.var (Lift.old Lift.here)))),?_⟩
  intro x hx z
  constructor
  · rintro ⟨y,hy,hz⟩
    rw [← (he _ hx _).mp hy] at hz
    exact (hd _ (m _ hx) _).mp hz
  · exact fun hz => ⟨_,(he _ hx _).mpr rfl,(hd _ (m _ hx) _).mpr hz⟩

theorem trans0 (e : Below r a b) (d : Below r b c) : Below r a c := by
  obtain ⟨_,f⟩ := toEmb e
  obtain ⟨_,g⟩ := toEmb d
  exact ofEmb h (compEmb f g)

theorem inv0 (e : Emb r a b f) (s : ∀ z, r z b → ∃ x, r x a ∧ f x = z) : Below r b a := by
  have : Nonempty M := ⟨a⟩
  choose! k hk using s
  obtain ⟨m,j,p,hp,he⟩ := e
  refine ofEmb h (f := k) ⟨fun x hx => (hk x hx).1, ?_, fun x y => r y a ∧ p y x,
    .and (.mem (.var Lift.here) (.const _)) (binAt hp (.var Lift.here) (.var (Lift.old Lift.here))),?_⟩
  · intro x y hx hy e
    exact (hk _ hx).2.symm.trans ((congrArg f e).trans (hk _ hy).2)
  · intro x hx y
    obtain ⟨hy,ey⟩ := hk _ hx
    constructor
    · exact fun z => j _ _ hy z.1 (ey.trans ((he _ z.1 _).mp z.2).symm)
    · rintro rfl
      exact ⟨hy,(he _ hy _).mpr ey⟩

theorem miss0 (e : Emb r a b f) (ab : ¬ Below r b a) : ∃ z, r z b ∧ ∀ x, r x a → f x ≠ z := by
  by_contra! k
  exact ab (inv0 h e k)
end NF
namespace NF
variable {M : Type} {r : Rel M} {a b c d t v g : M} {f : M → M}
  (h : Minus r false) (no : ¬ ∃ g, Shift r g)
include h

theorem tiny0 (e : Below r a b) (k : Tiny r b) : Tiny r a := by
  obtain ⟨y,hy⟩ := k
  obtain ⟨f,m,j,_⟩ := toEmb e
  obtain ⟨x,hx⟩ := h.inhabited a
  refine ⟨x, fun z => ⟨fun hz => .inl (j _ _ hz hx ?_),?_⟩⟩
  · exact (or_self_iff.mp ((hy _).mp (m _ hz))).trans (or_self_iff.mp ((hy _).mp (m _ hx))).symm
  · rintro (rfl|rfl) <;> exact hx

theorem min0 (k : Tiny r a) (b : M) : Below r a b := by
  obtain ⟨x,hx⟩ := k
  obtain ⟨y,hy⟩ := h.inhabited b
  refine ofEmb h (f := fun _ => y) ⟨fun _ _ => hy,?_,fun _ z => y = z,
    .eq (.const y) (.var Lift.here),fun _ _ _ => Iff.rfl⟩
  exact fun _ _ hu hv _ => (or_self_iff.mp ((hx _).mp hu)).trans (or_self_iff.mp ((hx _).mp hv)).symm

include no in
theorem onto0 (e : Emb r a a f) (z : M) (hz : r z a) : ∃ x, r x a ∧ f x = z := by
  classical
  obtain ⟨m,j,p,hp,he⟩ := e
  by_contra! bad
  let k := fun x => if r x a then f x else x
  have eq (x : M) : r (k x) a ↔ r x a := by
    by_cases hx : r x a
    · simp [k,hx,m x hx]
    · simp [k,hx]
  have inj : Function.Injective k := by
    intro x y e
    have iff : r x a ↔ r y a := (eq x).symm.trans (by rw [e]; exact eq y)
    by_cases hx : r x a
    · exact j _ _ hx (iff.mp hx) (by simpa [k,hx,iff.mp hx] using e)
    · simpa [k,hx,mt iff.mpr hx] using e
  have miss : ∀ x, k x ≠ z := by
    intro x e
    have hx := (eq x).mp (e.symm ▸ hz)
    exact bad _ hx (by simpa [k,hx] using e)
  let q := fun x y => (r x a ∧ p x y) ∨ (¬r x a ∧ x = y)
  have hq : Bin r q :=
    .or (.and (.mem (.var (Lift.old Lift.here)) (.const _)) hp)
      (.and (.neg (.mem (.var (Lift.old Lift.here)) (.const _))) (.eq (.var (Lift.old Lift.here)) (.var Lift.here)))
  have spec (x y) : q x y ↔ k x = y := by
    by_cases hx : r x a
    · simp [q,k,hx,he x hx]
    · simp [q,k,hx]
  obtain ⟨g,hg⟩ := encode h q hq ⟨z,k z,(spec _ _).mpr rfl⟩
  exact no ⟨g,k,inj,⟨z,miss⟩,fun x y => (hg _ _).trans (spec _ _)⟩

include no in
theorem strict0 (e : Emb r a b f) (z : M) (hz : r z b) (miss : ∀ x, r x a → f x ≠ z) :
    ¬ Below r b a := by
  intro ba
  obtain ⟨k,hk⟩ := toEmb ba
  obtain ⟨x,hx,hz'⟩ := onto0 h no (compEmb hk e) z hz
  exact miss _ (hk.1 _ hx) hz'

def More (r : Rel M) (a b : M) := ∃ z, ¬r z a ∧ ∀ x, r x b ↔ r x a ∨ x = z

theorem grow0 (e : Below r a b) (ne : ¬ Below r b a) (ac : More r a c) : Below r c b := by
  classical
  obtain ⟨f,hf⟩ := toEmb e
  obtain ⟨v,hv,miss⟩ := miss0 h hf ne
  obtain ⟨m,j,p,hp,s⟩ := hf
  obtain ⟨z,hz,k⟩ := ac
  let g := fun x => if r x a then f x else v
  have only (x) (hx : r x c) (nx : ¬ r x a) := ((k x).mp hx).resolve_left nx
  refine ofEmb h (f := g) ⟨?_,?_,fun x y => (r x a ∧ p x y) ∨ (¬ r x a ∧ v = y),
    .or (.and (.mem (.var (Lift.old Lift.here)) (.const _)) hp)
      (.and (.neg (.mem (.var (Lift.old Lift.here)) (.const _))) (.eq (.const _) (.var Lift.here))),?_⟩
  · intro x _
    unfold g
    split
    · exact m _ ‹_›
    · exact hv
  · intro x y hx hy e
    by_cases xx : r x a <;> by_cases yy : r y a <;> simp [g,xx,yy] at e
    · exact j _ _ xx yy e
    · exact (miss _ xx e).elim
    · exact (miss _ yy e.symm).elim
    · exact (only x hx xx).trans (only y hy yy).symm
  · intro x _ y
    by_cases hx : r x a
    · simp [g,hx,s _ hx]
    · simp [g,hx]

theorem cancel0 (ac : More r a c) (bd : More r b d) (cd : Below r c d) : Below r a b := by
  classical
  obtain ⟨z,hz,k⟩ := ac
  obtain ⟨w,hw,l⟩ := bd
  obtain ⟨f,m,j,p,hp,s⟩ := toEmb cd
  have hz' := (k z).mpr (.inr rfl)
  have sub (x) (hx : r x a) := (k x).mpr (.inl hx)
  let g := fun x => if f x = w then f z else f x
  have different (x) (hx : r x a) : f x ≠ f z :=
    fun e => hz ((j _ _ (sub _ hx) hz' e) ▸ hx)
  refine ofEmb h (f := g) ⟨?_,?_,fun x y => (p x w ∧ f z = y) ∨ (¬p x w ∧ p x y),
    .or (.and (binAt hp (.var (Lift.old Lift.here)) (.const _)) (.eq (.const _) (.var Lift.here)))
      (.and (.neg (binAt hp (.var (Lift.old Lift.here)) (.const _))) hp),?_⟩
  · intro x hx
    unfold g
    split
    · rename_i e
      exact ((l _).mp (m _ hz')).resolve_right (fun ee => different _ hx (e.trans ee.symm))
    · exact ((l _).mp (m _ (sub _ hx))).resolve_right ‹_›
  · intro x y hx hy e
    apply j _ _ (sub _ hx) (sub _ hy)
    unfold g at e
    split at e <;> split at e
    · exact (show f x = w from ‹_›).trans (show f y = w from ‹_›).symm
    · exact (different _ hy e.symm).elim
    · exact (different _ hx e).elim
    · exact e
  · intro x hx y
    by_cases xx : f x = w <;> simp [g,s x (sub _ hx),xx]

include no
theorem moreStrict (e : More r a b) : ¬ Below r b a := by
  obtain ⟨z,hz,k⟩ := e
  exact strict0 h no (a := a) (b := b) (f := id)
    ⟨fun x hx => (k x).mpr (.inl hx),fun _ _ _ _ e => e, Eq,
      .eq (.var (Lift.old Lift.here)) (.var Lift.here),fun _ _ _ => Iff.rfl⟩ z
    ((k z).mpr (.inr rfl)) (fun x hx e => hz ((show x = z from e) ▸ hx))

theorem moreMono (ac : More r a c) (bd : More r b d) (ab : Below r a b) : Below r c d := by
  obtain ⟨w,_,l⟩ := id bd
  have f := sub0 h (a := b) (b := d) (fun x hx => (l x).mpr (.inl hx))
  exact grow0 h (trans0 h ab f) (fun e => moreStrict h no bd (trans0 h e ab)) ac

-- Frege classes let us shift sizes without choosing representatives.
def CardOf (r : Rel M) (a c : M) := ∀ x, r x c ↔ EqSize r x a
def Next (r : Rel M) (s c d : M) :=
  ∃ a b, r a s ∧ CardOf r a c ∧ More r a b ∧ CardOf r b d

omit h no in
theorem fCard {I : Type} {D : Ctx M I} {x y : I → M} (hx : Var D (-1) x) (hy : Var D 0 y) :
    Form r D (fun i => CardOf r (x i) (y i)) :=
  .all (-1) (.iff (.mem (.var Lift.here) hy.w) (fEqSize (.var Lift.here) hx.w))

omit h no in
theorem fNext (s : M) : Bin r (Next r s) := by
  unfold Bin Next
  apply Form.ex (-1)
  apply Form.ex (-1)
  refine .and (.mem (.var (Lift.old Lift.here)) (.const _)) (.and
    (fCard (.var (Lift.old Lift.here)) (.var (Lift.old (Lift.old (Lift.old Lift.here))))) (.and ?_
    (fCard (.var Lift.here) (.var (Lift.old (Lift.old Lift.here))))))
  unfold More
  exact .ex (-2) (.and (.neg (.mem (.var Lift.here) (.var (Lift.old (Lift.old Lift.here)))))
    (.all (-2) (.iff (.mem (.var Lift.here) (.var (Lift.old (Lift.old Lift.here))))
      (.or (.mem (.var Lift.here) (.var (Lift.old (Lift.old (Lift.old Lift.here))))) (.eq (.var Lift.here) (.var (Lift.old Lift.here)))))))

omit no in
theorem cardExists (a : M) : ∃ c, CardOf r a c :=
  h.comp (fun x => EqSize r x a) (fEqSize (.var Lift.here) (.const _)) ⟨a,refl0 h a,refl0 h a⟩

omit no in
theorem cardEq (e : CardOf r a c) (k : CardOf r b d) : c = d ↔ EqSize r a b := by
  constructor
  · rintro rfl
    exact (k a).mp ((e a).mpr ⟨refl0 h a,refl0 h a⟩)
  · rintro ⟨ab,ba⟩
    apply ext0 h
    intro x
    rw [e,k]
    exact ⟨fun z => ⟨trans0 h z.1 ab, trans0 h ba z.2⟩,fun z => ⟨trans0 h z.1 ba, trans0 h ab z.2⟩⟩

theorem nextEq {s c' d' : M} (e : Next r s c d) (k : Next r s c' d') : c = c' ↔ d = d' := by
  obtain ⟨a,b,_,ac,ab,bd⟩ := e
  obtain ⟨x,y,_,xc,xy,yd⟩ := k
  rw [cardEq h ac xc,cardEq h bd yd]
  exact ⟨fun z => ⟨moreMono h no ab xy z.1,moreMono h no xy ab z.2⟩,
    fun z => ⟨cancel0 h ab xy z.1,cancel0 h xy ab z.2⟩⟩

-- Any internal family containing a singleton cannot be closed under
-- fresh one-point extension with room to extend every member.
theorem bounded0 (s : M) (seed : ∃ a, r a s ∧ Tiny r a)
    (room : ∀ a, r a s → ∃ b, More r a b ∧ r b s) : False := by
  obtain ⟨a,ha,ta⟩ := seed
  obtain ⟨c,hc⟩ := cardExists h a
  obtain ⟨t,ht⟩ := h.comp (fun x => ∃ y, r y s ∧ CardOf r y x)
    (.ex (-1) (.and (.mem (.var Lift.here) (.const s)) (fCard (.var Lift.here) (.var (Lift.old Lift.here)))))
    ⟨c,a,ha,hc⟩
  have total : ∀ x, r x t → ∃ y, Next r s x y ∧ r y t := by
    intro x hx
    obtain ⟨u,hu,cu⟩ := (ht x).mp hx
    obtain ⟨v,uv,hv⟩ := room _ hu
    obtain ⟨y,cy⟩ := cardExists h v
    exact ⟨y,⟨u,v,hu,cu,uv,cy⟩,(ht y).mpr ⟨v,hv,cy⟩⟩
  have : Nonempty M := ⟨a⟩
  choose! f hf using total
  have emb : Emb r t t f :=
    ⟨fun _ hx => (hf _ hx).2,fun _ _ hx hy => (nextEq h no (hf _ hx).1 (hf _ hy).1).mpr,
      Next r s,fNext s,fun _ hx _ => ⟨fun e => (nextEq h no (hf _ hx).1 e).mp rfl,
        fun e => e ▸ (hf _ hx).1⟩⟩
  obtain ⟨x,hx,eq⟩ := onto0 h no emb c ((ht c).mpr ⟨a,ha,hc⟩)
  obtain ⟨u,v,_,_,uv,cv⟩ := (hf x hx).1
  exact moreStrict h no uv (trans0 h ((cardEq h cv hc).mp eq).1 (min0 h ta u))

omit no in
theorem room0 (ab : Below r a b) (ba : ¬ Below r b a) : ∃ c, More r a c := by
  have fresh : ∃ z, ¬r z a := by
    by_contra! k
    exact ba (sub0 h fun x _ => k x)
  obtain ⟨z,hz⟩ := fresh
  obtain ⟨c,hc⟩ := h.comp (fun x => r x a ∨ x = z)
    (.or (.mem (.var Lift.here) (.const _)) (.eq (.var Lift.here) (.const _))) ⟨z,.inr rfl⟩
  exact ⟨c,z,hz,hc⟩

theorem total0 (a b : M) : Below r a b ∨ Below r b a := by
  by_contra! bad
  obtain ⟨c,hc⟩ := duo0 h a a
  have tc : Tiny r c := ⟨a,hc⟩
  obtain ⟨s,hs⟩ := h.comp (fun x => Below r x a ∧ Below r x b)
    (.and (fBelow (.var Lift.here) (.const _)) (fBelow (.var Lift.here) (.const _)))
    ⟨c,min0 h tc a,min0 h tc b⟩
  apply bounded0 h no s ⟨c,(hs _).mpr ⟨min0 h tc a,min0 h tc b⟩,tc⟩
  intro x hx
  obtain ⟨xa,xb⟩ := (hs x).mp hx
  have ax := fun e => bad.1 (trans0 h e xb)
  have bx := fun e => bad.2 (trans0 h e xa)
  obtain ⟨y,xy⟩ := room0 h xa ax
  exact ⟨y,xy,(hs _).mpr ⟨grow0 h xa ax xy,grow0 h xb bx xy⟩⟩

theorem max0 (s : M) : ∃ a, r a s ∧ ∀ b, r b s → Below r b a := by
  by_contra! bad
  obtain ⟨a,ha⟩ := h.inhabited s
  obtain ⟨c,hc⟩ := duo0 h a a
  have tc : Tiny r c := ⟨a,hc⟩
  obtain ⟨t,ht⟩ := h.comp (fun x => ∃ y, r y s ∧ Below r x y)
    (.ex 0 (.and (.mem (.var Lift.here) (.const _)) (fBelow (.var (Lift.old Lift.here)) (.var Lift.here))))
    ⟨c,a,ha,min0 h tc a⟩
  apply bounded0 h no t ⟨c,(ht _).mpr ⟨a,ha,min0 h tc a⟩,tc⟩
  intro x hx
  obtain ⟨y,hy,xy⟩ := (ht x).mp hx
  obtain ⟨z,hz,zy⟩ := bad _ hy
  have xz := trans0 h xy ((total0 h no y z).resolve_right zy)
  have zx := fun e => zy (trans0 h e xy)
  obtain ⟨w,xw⟩ := room0 h xz zx
  exact ⟨w,xw,(ht w).mpr ⟨z,hz,grow0 h xz zx xw⟩⟩
end NF

namespace NF
variable {M : Type} {r : Rel M} {a b c d : M} {f : M → M}

theorem up0 (h : Minus r false) (a : M) : ∃ t, Up r a t := by
  obtain ⟨x,hx⟩ := h.inhabited a
  obtain ⟨s,hs⟩ := duo0 h x x
  refine h.comp (fun s => ∃ x, r x a ∧ Duo r x x s) ?_ ⟨s,x,hx,hs⟩
  exact .ex (-1) (.and (.mem (.var Lift.here) (.const a))
    (fDuo (n := -1) (.var Lift.here) (.var Lift.here) (.var (Lift.old Lift.here))))

theorem pow0 (h : Minus r false) (a : M) : ∃ t, Pow r a t := by
  refine h.comp (fun s => ∀ x, r x s → r x a) ?_ ⟨a,fun _ hx => hx⟩
  exact .all (-1) (.imp (.mem (.var Lift.here) (.var (Lift.old Lift.here)))
    (.mem (.var Lift.here) (.const a)))

private def Direct (r : Rel M) (f : M → M) (s t : M) :=
  ∀ y, r y t ↔ ∃ x, r x s ∧ f x = y

-- The same direct-image graph works on either the singleton family or the
-- entire positive power object. All the sets whose images we take are inhabited.
private theorem imageEmb (h : Minus r false) (e : Emb r a b f)
    (sub : ∀ s, r s c → ∀ x, r x s → r x a)
    (maps : ∀ s t, r s c → Direct r f s t → r t d) :
    ∃ F, Emb r c d F ∧ ∀ s, r s c → Direct r f s (F s) := by
  classical
  obtain ⟨p,hp,hpf⟩ := e.2.2
  let q := fun s t => ∀ y, r y t ↔ ∃ x, r x s ∧ p x y
  have hq : Bin r q := by
    unfold Bin q
    refine .all (-1) (.iff (.mem (.var Lift.here) (.var (Lift.old Lift.here))) (.ex (-1)
      (.and (.mem (.var Lift.here) (.var (Lift.old (Lift.old (Lift.old Lift.here))))) ?_)))
    exact binAt (n := -1) hp (.var Lift.here) (.var (Lift.old Lift.here))
  have existsImage : ∀ s, ∃ t, r s c → q s t := by
    intro s
    by_cases hs : r s c
    · obtain ⟨x,hx⟩ := h.inhabited s
      have he : p x (f x) := (hpf x (sub s hs x hx) _).mpr rfl
      have hu : Un r (fun y => ∃ z, r z s ∧ p z y) := by
        unfold Un
        exact .ex 0 (.and (.mem (.var Lift.here) (.const s))
          (binAt (n := 0) hp (.var Lift.here) (.var (Lift.old Lift.here))))
      obtain ⟨t,ht⟩ := h.comp (fun y => ∃ z, r z s ∧ p z y) hu ⟨f x,x,hx,he⟩
      exact ⟨t,fun _ => ht⟩
    · exact ⟨s,fun hsc => (hs hsc).elim⟩
  choose F hF using existsImage
  have hi (s : M) (hs : r s c) : Direct r f s (F s) := by
    intro y
    refine (hF s hs y).trans ⟨?_,?_⟩
    · rintro ⟨x,hx,hxy⟩
      exact ⟨x,hx,(hpf x (sub s hs x hx) y).mp hxy⟩
    · rintro ⟨x,hx,hxy⟩
      exact ⟨x,hx,(hpf x (sub s hs x hx) y).mpr hxy⟩
  have reflect (s : M) (hs : r s c) (x : M) (hx : r x a) :
      r (f x) (F s) ↔ r x s := by
    refine (hi s hs (f x)).trans ⟨?_,fun hxs => ⟨x,hxs,rfl⟩⟩
    rintro ⟨y,hy,hyx⟩
    have eq := e.2.1 y x (sub s hs y hy) hx hyx
    rw [eq] at hy
    exact hy
  refine ⟨F,⟨fun s hs => maps s _ hs (hi s hs),?_,?_⟩,hi⟩
  · intro s t hs ht est
    apply ext0 h
    intro x
    by_cases hx : r x a
    · rw [← reflect s hs x hx, ← reflect t ht x hx, est]
    · exact ⟨fun hxs => (hx (sub s hs x hxs)).elim,fun hxt => (hx (sub t ht x hxt)).elim⟩
  · refine ⟨q,hq,fun s hs t => ⟨?_,?_⟩⟩
    · intro ht
      exact ext0 h (fun y => (hF s hs y).trans (ht y).symm)
    · intro et
      rw [← et]
      exact hF s hs

private theorem imageStrict (h : Minus r false) (no : ¬ ∃ g, Shift r g)
    (ab : ¬ Below r b a) (sub : ∀ s, r s c → ∀ x, r x s → r x a)
    (maps : ∀ F, Emb r a b F → ∀ s t, r s c → Direct r F s t → r t d)
    (cover : ∀ z, r z b → ∃ t, r t d ∧ r z t) : ¬ Below r d c := by
  obtain ⟨f,hf⟩ := toEmb ((total0 h no a b).resolve_right ab)
  obtain ⟨z,hz,hmiss⟩ := miss0 h hf ab
  obtain ⟨t,ht,hzt⟩ := cover z hz
  obtain ⟨F,hF,hi⟩ := imageEmb h hf sub (maps f hf)
  apply strict0 h no hF t ht
  intro s hs est
  rw [← est] at hzt
  obtain ⟨x,hx,hxz⟩ := (hi s hs z).mp hzt
  exact hmiss x (sub s hs x hx) hxz

private theorem upSub (e : Up r a c) (s : M) (hs : r s c) (x : M) (hx : r x s) : r x a := by
  obtain ⟨z,hz,hzs⟩ := (e s).mp hs
  rw [or_self_iff.mp ((hzs x).mp hx)]
  exact hz

private theorem upMaps (e : Up r a c) (e' : Up r b d) (f : M → M) (hf : Emb r a b f)
    (s t : M) (hs : r s c) (ht : Direct r f s t) : r t d := by
  obtain ⟨z,hz,hzs⟩ := (e s).mp hs
  refine (e' t).mpr ⟨f z,hf.1 z hz,fun y => ?_⟩
  refine (ht y).trans ⟨?_,?_⟩
  · rintro ⟨x,hx,hxy⟩
    rw [or_self_iff.mp ((hzs x).mp hx)] at hxy
    exact .inl hxy.symm
  · intro hy
    exact ⟨z,(hzs z).mpr (.inl rfl),(or_self_iff.mp hy).symm⟩

private theorem powMaps (e' : Pow r b d) (f : M → M) (hf : Emb r a b f)
    (e : Pow r a c) (s t : M) (hs : r s c) (ht : Direct r f s t) : r t d := by
  apply (e' t).mpr
  intro y hy
  obtain ⟨x,hx,hxy⟩ := (ht y).mp hy
  rw [← hxy]
  exact hf.1 x ((e s).mp hs x hx)

theorem upMono (h : Minus r false) (e : Up r a c) (e' : Up r b d)
    (ab : Below r a b) : Below r c d := by
  obtain ⟨f,hf⟩ := toEmb ab
  obtain ⟨F,hF,_⟩ := imageEmb h hf (upSub e) (upMaps e e' f hf)
  exact ofEmb h hF

theorem upStrict (h : Minus r false) (no : ¬ ∃ g, Shift r g) (e : Up r a c) (e' : Up r b d)
    (ab : ¬ Below r b a) : ¬ Below r d c := by
  apply imageStrict h no ab (upSub e) (upMaps e e')
  intro z hz
  obtain ⟨s,hs⟩ := duo0 h z z
  exact ⟨s,(e' s).mpr ⟨z,hz,hs⟩,(hs z).mpr (.inl rfl)⟩

theorem powMono (h : Minus r false) (e : Pow r a c) (e' : Pow r b d)
    (ab : Below r a b) : Below r c d := by
  obtain ⟨f,hf⟩ := toEmb ab
  obtain ⟨F,hF,_⟩ := imageEmb h hf (fun s => (e s).mp) (powMaps e' f hf e)
  exact ofEmb h hF

theorem powStrict (h : Minus r false) (no : ¬ ∃ g, Shift r g) (e : Pow r a c) (e' : Pow r b d)
    (ab : ¬ Below r b a) : ¬ Below r d c := by
  apply imageStrict h no ab (fun s => (e s).mp) (fun f hf => powMaps e' f hf e)
  exact fun z hz => ⟨b,(e' b).mpr (fun _ hx => hx),hz⟩

end NF
namespace NF
variable {M : Type} {r : Rel M} {a b c d t : M}

private theorem matchSize (h : Minus r false) {R : Rel M} (hr : Bin r R)
    (tot : ∀ x, r x a → ∃ y, r y b ∧ R x y)
    (onto : ∀ y, r y b → ∃ x, r x a ∧ R x y)
    (fn : ∀ x y z, R x y → R x z → y = z)
    (inj : ∀ x y z, R x z → R y z → x = y) : EqSize r a b := by
  obtain ⟨x,hx⟩ := h.inhabited a
  obtain ⟨y,_,hxy⟩ := tot x hx
  obtain ⟨g,hg⟩ := encode h R hr ⟨x,y,hxy⟩
  have rev : Bin r (fun y x => R x y) :=
    binAt (n := 0) hr (.var Lift.here) (.var (Lift.old Lift.here))
  obtain ⟨k,hk⟩ := encode h (fun y x => R x y) rev ⟨y,x,hxy⟩
  constructor
  · refine ⟨g, fun w hw => ?_⟩
    obtain ⟨v,hv,e⟩ := tot w hw
    exact ⟨v,hv,(hg w v).mpr e, fun z hz => fn w z v ((hg w z).mp hz) e,
      fun z hz => inj z w v ((hg z v).mp hz) e⟩
  · refine ⟨k, fun v hv => ?_⟩
    obtain ⟨w,hw,e⟩ := onto v hv
    exact ⟨w,hw,(hk v w).mpr e, fun z hz => inj z w v ((hk v z).mp hz) e,
      fun z hz => fn w z v ((hk z w).mp hz) e⟩

private theorem singRead (e : Duo r a a c) (f : Duo r b b c) : a = b :=
  or_self_iff.mp ((f a).mp ((e a).mpr (.inl rfl)))

private theorem singWrite (h : Minus r false) (e : Duo r a a b) (f : Duo r a a c) : b = c :=
  ext0 h (fun x => (e x).trans (f x).symm)

private theorem upRead (h : Minus r false) (e : Up r a c) (f : Up r b c) : a = b := by
  apply ext0 h
  intro x
  obtain ⟨s,hs⟩ := duo0 h x x
  constructor
  · intro hx
    obtain ⟨y,hy,ey⟩ := (f s).mp ((e s).mpr ⟨x,hx,hs⟩)
    exact singRead ey hs ▸ hy
  · intro hx
    obtain ⟨y,hy,ey⟩ := (e s).mp ((f s).mpr ⟨x,hx,hs⟩)
    exact singRead ey hs ▸ hy

-- Every nonempty part of a singleton family is itself a singleton family.
private theorem unpackUp (h : Minus r false) (u : Up r a b)
    (sub : ∀ z, r z c → r z b) : ∃ x, Up r x c ∧ ∀ z, r z x → r z a := by
  let P := fun z => ∃ s, r s c ∧ Duo r z z s
  have hP : Un r P := by
    unfold Un P
    exact .ex 1 (.and (.mem (.var Lift.here) (.const c))
      (fDuo (n := 0) (.var (Lift.old Lift.here)) (.var (Lift.old Lift.here)) (.var Lift.here)))
  obtain ⟨s,hs⟩ := h.inhabited c
  obtain ⟨z,_,hz⟩ := (u s).mp (sub s hs)
  obtain ⟨x,hx⟩ := h.comp P hP ⟨z,s,hs,hz⟩
  refine ⟨x, ?_, ?_⟩
  · intro w
    constructor
    · intro hw
      obtain ⟨y,_,hy⟩ := (u w).mp (sub w hw)
      exact ⟨y,(hx y).mpr ⟨w,hw,hy⟩,hy⟩
    · rintro ⟨y,hy,ew⟩
      obtain ⟨v,hv,ev⟩ := (hx y).mp hy
      exact singWrite h ev ew ▸ hv
  · intro y hy
    obtain ⟨v,hv,ev⟩ := (hx y).mp hy
    obtain ⟨w,hw,ew⟩ := (u v).mp (sub v hv)
    exact singRead ew ev ▸ hw

-- The homogeneous correspondence {X} ↔ {{x} | x ∈ X}.
theorem recode (h : Minus r false) (u : Up r a b) (p : Pow r a c)
    (v : Up r c d) (q : Pow r b t) : EqSize r d t := by
  let R := fun w z => ∃ x, Duo r x x w ∧ Up r x z
  have hr : Bin r R := by
    unfold Bin R
    exact .ex (-1) (.and
      (fDuo (n := -1) (.var Lift.here) (.var Lift.here) (.var (Lift.old (Lift.old Lift.here))))
      (fUp (n := -1) (.var Lift.here) (.var (Lift.old Lift.here))))
  apply matchSize h hr
  · intro w hw
    obtain ⟨x,hx,ex⟩ := (v w).mp hw
    obtain ⟨z,hz⟩ := up0 h x
    refine ⟨z,(q z).mpr ?_,x,ex,hz⟩
    intro s hs
    obtain ⟨y,hy,ey⟩ := (hz s).mp hs
    exact (u s).mpr ⟨y,(p x).mp hx y hy,ey⟩
  · intro z hz
    obtain ⟨x,hx,sub⟩ := unpackUp h u ((q z).mp hz)
    obtain ⟨w,ew⟩ := duo0 h x x
    exact ⟨w,(v w).mpr ⟨x,(p x).mpr sub,ew⟩,x,ew,hx⟩
  · rintro w y z ⟨x,ex,hy⟩ ⟨x',ex',hz⟩
    have e := singRead ex ex'
    subst x'
    exact ext0 h (fun s => (hy s).trans (hz s).symm)
  · rintro w y z ⟨x,ex,hx⟩ ⟨x',ex',hx'⟩
    have e := upRead h hx hx'
    subst x'
    exact singWrite h ex ex'

theorem decode0 (h : Minus r false) (u : Up r a b) (e : Below r c b) :
    ∃ x y, Up r x y ∧ EqSize r c y := by
  obtain ⟨f,hf⟩ := toEmb e
  obtain ⟨R,hr,he⟩ := hf.2.2
  let P := fun z => ∃ w, r w c ∧ R w z
  have hp : Un r P := by
    unfold Un P
    exact .ex 0 (.and (.mem (.var Lift.here) (.const c))
      (binAt (n := 0) hr (.var Lift.here) (.var (Lift.old Lift.here))))
  obtain ⟨w,hw⟩ := h.inhabited c
  obtain ⟨y,hy⟩ := h.comp P hp ⟨f w,w,hw,(he w hw _).mpr rfl⟩
  have onto : ∀ z, r z y → ∃ x, r x c ∧ f x = z := by
    intro z hz
    obtain ⟨x,hx,hxz⟩ := (hy z).mp hz
    exact ⟨x,hx,(he x hx z).mp hxz⟩
  have sub : ∀ z, r z y → r z b := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := onto z hz
    exact hf.1 x hx
  obtain ⟨x,hx,_⟩ := unpackUp h u sub
  have ey : Emb r c y f :=
    ⟨fun z hz => (hy _).mpr ⟨z,hz,(he z hz _).mpr rfl⟩,hf.2⟩
  exact ⟨x,y,hx,ofEmb h ey,inv0 h ey onto⟩

theorem two0 (h : Minus r false) :
    ∃ a t, ¬ Tiny r a ∧ Up r a t ∧ EqSize r a t := by
  obtain ⟨x,y,hxy⟩ := h.two
  obtain ⟨a,ha⟩ := duo0 h x y
  obtain ⟨s,hs⟩ := duo0 h x x
  obtain ⟨w,hw⟩ := duo0 h y y
  obtain ⟨t,ht⟩ := up0 h a
  have hsw : s ≠ w := by
    intro e
    subst w
    exact hxy (singRead hs hw)
  have xa : r x a := (ha x).mpr (.inl rfl)
  have ya : r y a := (ha y).mpr (.inr rfl)
  refine ⟨a,t,?_,ht,?_⟩
  · rintro ⟨z,hz⟩
    exact hxy ((or_self_iff.mp ((hz x).mp xa)).trans (or_self_iff.mp ((hz y).mp ya)).symm)
  let R := fun i j => (i = x ∧ j = s) ∨ (i = y ∧ j = w)
  have hr : Bin r R := by
    unfold Bin R
    exact .or (.and (.eq (.var (Lift.old Lift.here)) (.const x)) (.eq (.var Lift.here) (.const s)))
      (.and (.eq (.var (Lift.old Lift.here)) (.const y)) (.eq (.var Lift.here) (.const w)))
  apply matchSize h hr
  · intro i hi
    rcases (ha i).mp hi with rfl | rfl
    · exact ⟨s,(ht s).mpr ⟨_,xa,hs⟩,.inl ⟨rfl,rfl⟩⟩
    · exact ⟨w,(ht w).mpr ⟨_,ya,hw⟩,.inr ⟨rfl,rfl⟩⟩
  · intro j hj
    obtain ⟨i,hi,ei⟩ := (ht j).mp hj
    refine ⟨i,hi,?_⟩
    rcases (ha i).mp hi with rfl | rfl
    · exact .inl ⟨rfl,singWrite h ei hs⟩
    · exact .inr ⟨rfl,singWrite h ei hw⟩
  · intro i j k e e'
    unfold R at e e'
    grind
  · intro i j k e e'
    unfold R at e e'
    grind
end NF

namespace NF

variable {M : Type} {r : Rel M} {a b c d t x y : M}

-- Positive exponentiation on object sizes. A singleton image at the
-- input gives the same level as the family of nonempty subsets.
def Step (r : Rel M) (a b : M) :=
  ∃ x t p, Up r x t ∧ Pow r x p ∧ EqSize r a t ∧ EqSize r b p

structure Laws (r : Rel M) : Prop where
  largest : ∀ s, ∃ a, r a s ∧ ∀ b, r b s → Below r b a
  congr : ∀ {a b c}, EqSize r a b → (Step r a c ↔ Step r b c)
  unique : ∀ {a b c}, Step r a b → Step r a c → EqSize r b c
  growth : ∀ {a b}, Step r a b → ¬ Tiny r a → ¬ Below r b a ∧ ¬ Tiny r b
  bigUp : ∀ {a t}, Up r a t → ¬ Tiny r a → ¬ Tiny r t
  liftStep : ∀ {a b t}, Up r a t → Step r a b → ∃ u, Up r b u ∧ Step r t u
  last : ∀ {a t}, Up r a t → (¬ ∃ b, Step r a b) → ∃ p, Step r t p ∧ ¬ ∃ q, Step r p q
  two : ∃ a t, ¬ Tiny r a ∧ Up r a t ∧ EqSize r a t

private theorem lawsRefl (h : Minus r false) (a : M) : EqSize r a a :=
  ⟨refl0 h a, refl0 h a⟩

private theorem lawsSym (e : EqSize r a b) : EqSize r b a := ⟨e.2, e.1⟩

private theorem lawsTr (h : Minus r false) (e : EqSize r a b) (f : EqSize r b c) :
    EqSize r a c := ⟨trans0 h e.1 f.1, trans0 h f.2 e.2⟩

private theorem lawsCong (h : Minus r false) (e : EqSize r a b) (s : Step r a c) :
    Step r b c := by
  obtain ⟨x, t, p, u, v, ea, ec⟩ := s
  exact ⟨x, t, p, u, v, lawsTr h (lawsSym e) ea, ec⟩

private theorem lawsUnique (h : Minus r false) (no : ¬ ∃ g, Shift r g)
    (s : Step r a b) (s' : Step r a c) : EqSize r b c := by
  obtain ⟨x, i, p, ui, vp, ei, ep⟩ := s
  obtain ⟨y, j, q, uj, vq, ej, eq⟩ := s'
  have ij := lawsTr h (lawsSym ei) ej
  have xy : Below r x y := by
    by_contra hn
    exact upStrict h no uj ui hn ij.1
  have yx : Below r y x := by
    by_contra hn
    exact upStrict h no ui uj hn ij.2
  have pq : EqSize r p q := ⟨powMono h vp vq xy, powMono h vq vp yx⟩
  exact lawsTr h (lawsTr h ep pq) (lawsSym eq)

private theorem lawsBigUp (h : Minus r false) (u : Up r a t)
    (ha : ¬ Tiny r a) : ¬ Tiny r t := by
  rintro ⟨s, hs⟩
  obtain ⟨b, hb, db⟩ := (u s).mp ((hs s).mpr (.inl rfl))
  apply ha
  refine ⟨b, fun z => ?_⟩
  constructor
  · intro hz
    obtain ⟨w, dw⟩ := duo0 h z z
    have ew := (hs w).mp ((u w).mpr ⟨z, hz, dw⟩)
    have e : w = s := ew.elim id id
    subst w
    exact (db z).mp ((dw z).mpr (.inl rfl))
  · rintro (rfl | rfl) <;> exact hb

private theorem lawsGrow (h : Minus r false) (no : ¬ ∃ g, Shift r g)
    (s : Step r a b) (ha : ¬ Tiny r a) : ¬ Below r b a ∧ ¬ Tiny r b := by
  obtain ⟨x, i, p, ui, vp, ei, ep⟩ := s
  have sub : ∀ z, r z i → r z p := by
    intro z hz
    obtain ⟨w, hw, dw⟩ := (ui z).mp hz
    apply (vp z).mpr
    intro v hv
    rcases (dw v).mp hv with rfl | rfl <;> exact hw
  have big : ¬ Tiny r x := by
    rintro ⟨w, hw⟩
    obtain ⟨d, hd⟩ := duo0 h w w
    apply ha
    apply tiny0 h ei.1
    refine ⟨d, fun z => ?_⟩
    constructor
    · intro hz
      obtain ⟨v, hv, dv⟩ := (ui z).mp hz
      have e : v = w := ((hw v).mp hv).elim id id
      subst v
      exact .inl (ext0 h (fun y => (dv y).trans (hd y).symm))
    · have hd' := (ui d).mpr ⟨w, (hw w).mpr (.inl rfl), hd⟩
      rintro (rfl | rfl) <;> exact hd'
  have ex : Emb r i p id := by
    refine ⟨sub, fun _ _ _ _ e => e, (fun a b => a = b), ?_, fun _ _ _ => Iff.rfl⟩
    exact Form.eq (n := 0) (.var (Lift.old Lift.here)) (.var Lift.here)
  have miss : ∀ z, r z i → id z ≠ x := by
    intro z hz e
    change z = x at e
    subst z
    obtain ⟨v, _, hv⟩ := (ui x).mp hz
    exact big ⟨v, hv⟩
  have hp := strict0 h no ex x ((vp x).mpr fun _ e => e) miss
  have ab := trans0 h (trans0 h ei.1 (sub0 h sub)) ep.2
  exact ⟨fun ba => hp (trans0 h (trans0 h ep.2 ba) ei.1), fun hb => ha (tiny0 h ab hb)⟩

private theorem lawsLift (h : Minus r false) (u : Up r a t) (s : Step r a b) :
    ∃ v, Up r b v ∧ Step r t v := by
  obtain ⟨x, i, p, ui, vp, ei, ep⟩ := s
  obtain ⟨v, uv⟩ := up0 h b
  obtain ⟨w, uw⟩ := up0 h p
  obtain ⟨q, vq⟩ := pow0 h i
  obtain ⟨d, vd⟩ := pow0 h a
  have vw : EqSize r v w := ⟨upMono h uv uw ep.1, upMono h uw uv ep.2⟩
  have qd : EqSize r q d := ⟨powMono h vq vd ei.2, powMono h vd vq ei.1⟩
  exact ⟨v, uv, a, t, d, u, vd, lawsRefl h t, lawsTr h (lawsTr h vw (recode h ui vp uw vq)) qd⟩

-- The step is defined exactly up to the size of the singleton family K.
-- P(K) has size K since P(V) = V. Thus x above K has P(x) above K.
private theorem lawsLast (h : Minus r false) (no : ¬ ∃ g, Shift r g)
    (u : Up r a t) (stop : ¬ ∃ b, Step r a b) : ∃ p, Step r t p ∧ ¬ ∃ q, Step r p q := by
  obtain ⟨v, hv⟩ := h.comp (fun x => x = x)
    (Form.eq (n := 0) (.var Lift.here) (.var Lift.here)) ⟨a, rfl⟩
  have allv (z : M) : r z v := (hv z).mpr rfl
  have vv : Pow r v v := fun z => ⟨fun _ x _ => allv x, fun _ => allv z⟩
  obtain ⟨k, uk⟩ := up0 h v
  obtain ⟨d, vd⟩ := pow0 h k
  have kd := recode h uk vv uk vd
  have high : ¬ Below r a k := by
    intro e
    obtain ⟨w, y, wy, ey⟩ := decode0 h uk e
    obtain ⟨b, vb⟩ := pow0 h w
    exact stop ⟨b, w, y, b, wy, vb, ey, lawsRefl h b⟩
  obtain ⟨p, vp⟩ := pow0 h a
  refine ⟨p, ⟨a, t, p, u, vp, lawsRefl h t, lawsRefl h p⟩, ?_⟩
  rintro ⟨q, x, i, z, ui, _, ei, _⟩
  have xv : Below r x v := sub0 h (fun y _ => allv y)
  exact powStrict h no vd vp high (trans0 h (trans0 h ei.1 (upMono h ui uk xv)) kd.1)

theorem laws0 (h : Minus r false) (no : ¬ ∃ g, Shift r g) : Laws r where
  largest := max0 h no
  congr e := ⟨lawsCong h e, lawsCong h (lawsSym e)⟩
  unique := lawsUnique h no
  growth := lawsGrow h no
  bigUp := lawsBigUp h
  liftStep := lawsLift h
  last := lawsLast h no
  two := two0 h

end NF

namespace NF

variable {M I : Type} {r : Rel M} {D : Ctx M I} {n : ℤ} {x y : I → M}

private theorem colStep (hx : Var D n x) (hy : Var D n y) :
    Form r D (fun i => Step r (x i) (y i)) := by
  unfold Step
  apply Form.ex (n-1)
  apply Form.ex n
  apply Form.ex n
  apply Form.and
  · apply fUp (n := n-1)
    · exact .var (Lift.old (Lift.old Lift.here))
    · rw [sub_add_cancel]
      exact .var (Lift.old Lift.here)
  apply Form.and
  · apply fPow (n := n-1)
    · exact .var (Lift.old (Lift.old Lift.here))
    · rw [sub_add_cancel]
      exact .var Lift.here
  exact .and (fEqSize hx.w.w.w (.var (Lift.old Lift.here))) (fEqSize hy.w.w.w (.var Lift.here))

-- A color witness is an internal class whose members are terminal
-- or return to that class after two edges.
private def Hue (r : Rel M) (a : M) :=
  ∃ s, r a s ∧ ∀ x, r x s →
    (¬ ∃ b, Step r x b) ∨ ∃ b c, Step r x b ∧ Step r b c ∧ r c s

private theorem colHue (hx : Var D n x) : Form r D (fun i => Hue r (x i)) := by
  unfold Hue
  apply Form.ex (n+1)
  apply Form.and
  · exact Form.mem hx.w (.var Lift.here)
  apply Form.all n
  apply Form.imp
  · exact Form.mem (n := n) (.var Lift.here) (.var (Lift.old Lift.here))
  apply Form.or
  · apply Form.neg
    apply Form.ex n
    exact colStep (n := n) (.var (Lift.old Lift.here)) (.var Lift.here)
  apply Form.ex n
  apply Form.ex n
  apply Form.and
  · exact colStep (n := n) (.var (Lift.old (Lift.old Lift.here))) (.var (Lift.old Lift.here))
  apply Form.and
  · exact colStep (n := n) (.var (Lift.old Lift.here)) (.var Lift.here)
  · exact Form.mem (n := n) (.var Lift.here) (.var (Lift.old (Lift.old (Lift.old Lift.here))))

private theorem hueIff (h : Minus r false) (a : M) : Hue r a ↔
    (¬ ∃ b, Step r a b) ∨ ∃ b c, Step r a b ∧ Step r b c ∧ Hue r c := by
  constructor
  · rintro ⟨s, ha, hs⟩
    rcases hs a ha with ht | ⟨b, c, hab, hbc, hc⟩
    · exact .inl ht
    · exact .inr ⟨b, c, hab, hbc, s, hc, hs⟩
  · rintro (ht | ⟨b, c, hab, hbc, s, hc, hs⟩)
    · obtain ⟨t, ht'⟩ := h.comp (fun x => x = a)
        (Form.eq (n := 0) (.var Lift.here) (.const a)) ⟨a, rfl⟩
      refine ⟨t, (ht' a).mpr rfl, fun x hx => ?_⟩
      obtain rfl := (ht' x).mp hx
      exact .inl ht
    · obtain ⟨t, hr⟩ := h.comp (fun x => x = a ∨ r x s)
        (Form.or (Form.eq (n := 0) (.var Lift.here) (.const a))
          (Form.mem (n := 0) (.var Lift.here) (.const s))) ⟨a, .inl rfl⟩
      refine ⟨t, (hr a).mpr (.inl rfl), fun x hx => ?_⟩
      rcases (hr x).mp hx with rfl | hxs
      · exact .inr ⟨b, c, hab, hbc, (hr c).mpr (.inr hc)⟩
      rcases hs x hxs with ht | ⟨d, e, hxd, hde, he⟩
      · exact .inl ht
      · exact .inr ⟨d, e, hxd, hde, (hr e).mpr (.inr he)⟩

private theorem hueCong (h : Minus r false) (l : Laws r) {a b : M}
    (hab : EqSize r a b) : Hue r a ↔ Hue r b := by
  rw [hueIff h a, hueIff h b]
  exact or_congr (not_congr (exists_congr fun _ => l.congr hab))
    (exists_congr fun _ => exists_congr fun _ => and_congr (l.congr hab) Iff.rfl)

private theorem hueFlip (h : Minus r false) (l : Laws r) {a b : M}
    (ha : ¬ Tiny r a) (hab : Step r a b) : ¬ (Hue r a ↔ Hue r b) := by
  intro he
  let bad := fun x => ¬ Tiny r x ∧ ∃ y, Step r x y ∧ (Hue r x ↔ Hue r y)
  have hf : Form r (One M) (fun i => bad i.2) := by
    unfold bad
    apply Form.and
    · exact Form.neg (fTiny (n := 0) (.var Lift.here))
    apply Form.ex 0
    apply Form.and
    · exact colStep (n := 0) (.var (Lift.old Lift.here)) (.var Lift.here)
    exact Form.iff (colHue (n := 0) (.var (Lift.old Lift.here))) (colHue (n := 0) (.var Lift.here))
  obtain ⟨s, hs⟩ := h.comp bad hf ⟨a, ha, b, hab, he⟩
  obtain ⟨x, hx, hmax⟩ := l.largest s
  obtain ⟨hbig, y, hxy, heq⟩ := (hs x).mp hx
  obtain ⟨hn, hy⟩ := l.growth hxy hbig
  by_cases hy' : Hue r y
  · rcases (hueIff h x).mp (heq.mpr hy') with ht | ⟨w, z, hxw, hwz, hz⟩
    · exact ht ⟨y, hxy⟩
    have hyz := (l.congr (l.unique hxw hxy)).mp hwz
    exact hn (hmax y ((hs y).mpr ⟨hy, z, hyz, iff_of_true hy' hz⟩))
  · have hout : ∃ z, Step r y z := by
      by_contra ht
      exact hy' ((hueIff h y).mpr (.inl ht))
    obtain ⟨z, hyz⟩ := hout
    have hz : ¬ Hue r z := fun hz =>
      hy' (heq.mp ((hueIff h x).mpr (.inr ⟨y, z, hxy, hyz, hz⟩)))
    exact hn (hmax y ((hs y).mpr ⟨hy, z, hyz, iff_of_false hy' hz⟩))

theorem colorFalse (h : Minus r false) (l : Laws r) : False := by
  let bad := fun x => ¬ Tiny r x ∧ ∃ t, Up r x t ∧ (Hue r x ↔ Hue r t)
  have hf : Form r (One M) (fun i => bad i.2) := by
    unfold bad
    apply Form.and
    · exact Form.neg (fTiny (n := 0) (.var Lift.here))
    apply Form.ex 1
    apply Form.and
    · exact fUp (n := 0) (.var (Lift.old Lift.here)) (.var Lift.here)
    exact Form.iff (colHue (n := 0) (.var (Lift.old Lift.here))) (colHue (n := 1) (.var Lift.here))
  obtain ⟨a, t, ha, hat, he⟩ := l.two
  obtain ⟨s, hs⟩ := h.comp bad hf ⟨a, ha, t, hat, hueCong h l he⟩
  obtain ⟨x, hx, hmax⟩ := l.largest s
  obtain ⟨hbig, y, hxy, heq⟩ := (hs x).mp hx
  have hy := l.bigUp hxy hbig
  by_cases hx' : ∃ z, Step r x z
  · obtain ⟨z, hxz⟩ := hx'
    obtain ⟨w, hzw, hyw⟩ := l.liftStep hxy hxz
    obtain ⟨hn, hz⟩ := l.growth hxz hbig
    have h1 := hueFlip h l hbig hxz
    have h2 := hueFlip h l hy hyw
    have hw : Hue r z ↔ Hue r w := by
      by_cases hxcol : Hue r x
      · exact iff_of_false (fun hz' => h1 (iff_of_true hxcol hz'))
          (fun hw' => h2 (iff_of_true (heq.mp hxcol) hw'))
      · have hycol := mt heq.mpr hxcol
        exact iff_of_true (by by_contra hz'; exact h1 (iff_of_false hxcol hz'))
          (by by_contra hw'; exact h2 (iff_of_false hycol hw'))
    exact hn (hmax z ((hs z).mpr ⟨hz, w, hzw, hw⟩))
  · obtain ⟨p, hyp, hp⟩ := l.last hxy hx'
    exact hueFlip h l hy hyp (iff_of_true (heq.mp ((hueIff h x).mpr (.inl hx')))
      ((hueIff h p).mpr (.inl hp)))

end NF
namespace NF
variable {M : Type} {r : Rel M} {u : Bool}

namespace Encoding
open Formula
def every (k : ℕ) (p : Formula) := neg (ex k (neg p))
def impl (p q : Formula) := neg (and p (neg q))
def bothWays (p q : Formula) := and (impl p q) (impl q p)
def either (p q : Formula) := impl (neg p) q
def flag : Bool → Formula
  | true => eq 2 2
  | false => neg (eq 2 2)

variable (r : Rel M) (s : ℕ → M)

theorem everyEval (k : ℕ) (p : Formula) :
    (every k p).eval r s ↔ ∀ x, p.eval r (Function.update s k x) := by
  simp [every, Formula.eval]

theorem implEval (p q : Formula) :
    (impl p q).eval r s ↔ (p.eval r s → q.eval r s) := by
  simp [impl, Formula.eval]

theorem bothEval (p q : Formula) :
    (bothWays p q).eval r s ↔ (p.eval r s ↔ q.eval r s) := by
  simp only [bothWays, Formula.eval, implEval, iff_iff_implies_and_implies]

theorem eitherEval (p q : Formula) :
    (either p q).eval r s ↔ p.eval r s ∨ q.eval r s := by
  rw [either, implEval, Formula.eval]
  tauto

theorem flagEval (b : Bool) : (flag b).eval r s ↔ b = true := by
  cases b <;> simp [flag, Formula.eval]

-- 0,1 are the membership arguments, 2,3 the exception and graph.
-- 4..6 serve as quantified arguments of the graph. 7..10 are local.
def sameF (i j : ℕ) := every 10 (bothWays (mem 10 i) (mem 10 j))
def duoF (i j k : ℕ) := every 10 (bothWays (mem 10 k) (either (eq 10 i) (eq 10 j)))
def pairF (i j : ℕ) :=
  ex 8 (ex 9 (and (duoF i i 8) (and (duoF i j 9) (duoF 8 9 7))))
def edgeF (i j : ℕ) := ex 7 (and (pairF i j) (mem 7 3))

theorem sameEval (i j : ℕ) (hi : i < 10) (hj : j < 10) :
    (sameF i j).eval r s ↔ Same r (s i) (s j) := by
  simp [sameF, everyEval, bothEval, Formula.eval, Same,
    ne_of_lt hi, ne_of_lt hj]

theorem duoEval (i j k : ℕ) (hi : i < 10) (hj : j < 10) (hk : k < 10) :
    (duoF i j k).eval r s ↔ Duo r (s i) (s j) (s k) := by
  simp [duoF, everyEval, bothEval, eitherEval, Formula.eval, Duo,
    ne_of_lt hi, ne_of_lt hj, ne_of_lt hk]

theorem pairEval (i j : ℕ) (hi : i < 8) (hj : j < 8) :
    (pairF i j).eval r s ↔ Pair r (s i) (s j) (s 7) := by
  have hi' : i < 10 := by omega
  have hj' : j < 10 := by omega
  simp [pairF, Formula.eval, duoEval, Pair, hi', hj',
    ne_of_lt hi, ne_of_lt hj, show i ≠ 9 by omega, show j ≠ 9 by omega]

theorem edgeEval (i j : ℕ) (hi : i < 7) (hj : j < 7) :
    (edgeF i j).eval r s ↔ Edge r (s 3) (s i) (s j) := by
  have hi' : i < 8 := by omega
  have hj' : j < 8 := by omega
  simp [edgeF, Formula.eval, pairEval, Edge, hi', hj',
    ne_of_lt hi, ne_of_lt hj]

def bodyF := ex 4 (and (impl (sameF 4 2) (eq 4 2)) (and (edgeF 4 1) (mem 0 4)))

theorem bodyEval (x y : M) :
    bodyF.eval r (Function.update (Function.update s 0 x) 1 y) ↔ New r (s 2) (s 3) x y := by
  simp [bodyF, Formula.eval, implEval, sameEval, edgeEval, New, Good]

def extF (b : Bool) :=
  every 4 (every 5 (impl (sameF 4 5) (either (eq 4 5) (and (flag b) (sameF 4 2)))))

theorem extEval (b : Bool) :
    (extF b).eval r s ↔
    ∀ a c, Same r a c → a = c ∨ (b = true ∧ Same r a (s 2)) := by
  simp [extF, everyEval, implEval, sameEval, eitherEval, flagEval, Formula.eval]

def shiftF :=
  and (every 4 (ex 5 (edgeF 4 5)))
    (and (every 4 (every 5 (every 6 (impl (edgeF 4 5) (impl (edgeF 4 6) (eq 5 6))))))
      (and (every 4 (every 5 (every 6 (impl (edgeF 4 6) (impl (edgeF 5 6) (eq 4 5))))))
        (ex 5 (every 4 (neg (edgeF 4 5))))))

theorem shiftEval : shiftF.eval r s ↔ Shift r (s 3) := by
  have aux : shiftF.eval r s ↔
      (∀ x, ∃ y, Edge r (s 3) x y) ∧
      (∀ x y z, Edge r (s 3) x y → Edge r (s 3) x z → y = z) ∧
      (∀ x y z, Edge r (s 3) x z → Edge r (s 3) y z → x = y) ∧
      (∃ y, ∀ x, ¬ Edge r (s 3) x y) := by
    simp [shiftF, everyEval, implEval, edgeEval, Formula.eval]
  rw [aux]
  constructor
  · rintro ⟨tot, fn, inj, b, miss⟩
    choose f hf using tot
    refine ⟨f, ?_, ⟨b, ?_⟩, ?_⟩
    · intro x y e
      exact inj x y (f y) (e ▸ hf x) (hf y)
    · intro x e
      exact miss x (e ▸ hf x)
    · intro x y
      exact ⟨fn x (f x) y (hf x), fun e => e ▸ hf x⟩
  · rintro ⟨f, inj, ⟨b, miss⟩, hf⟩
    exact ⟨fun x => ⟨f x, (hf _ _).mpr rfl⟩,
      fun x y z a c => ((hf x y).mp a).symm.trans ((hf x z).mp c),
      fun x y z a c => inj (((hf x z).mp a).trans ((hf y z).mp c).symm),
      b, fun x a => miss x ((hf x b).mp a)⟩

def gapF (b : Bool) :=
  impl (flag (!b)) (every 4 (every 5 (impl (neg (ex 6 (edgeF 6 4)))
    (impl (neg (ex 6 (edgeF 6 5))) (eq 4 5)))))

theorem gapEval (b : Bool) :
    (gapF b).eval r s ↔
    (b = false → ∀ a c, (¬ ∃ x, Edge r (s 3) x a) → (¬ ∃ x, Edge r (s 3) x c) → a = c) := by
  cases b <;> simp [gapF, everyEval, implEval, flagEval, edgeEval, Formula.eval]

def guardF (b : Bool) := and (extF b) (and shiftF (gapF b))

theorem guardEval (b : Bool) :
    (guardF b).eval r s ↔ Guard r b (s 2) (s 3) := by
  simp only [guardF, Formula.eval, extEval, shiftEval, gapEval, Guard]

end Encoding

-- Each retained old representative has exactly its old extension in
-- the new structure, at the address given by the internal injection.
theorem newFull (h : Minus r u) {v g : M} (hg : Guard r u v g) :
    Full (New r v g) u := by
  have hInf := newInf h hg
  obtain ⟨hext, ⟨f, fi, ⟨b, miss⟩, hf⟩, gap⟩ := hg
  have atF : ∀ z, Good r v z → ∀ x, New r v g x (f z) ↔ r x z := by
    intro z hz x
    constructor
    · rintro ⟨w, -, ew, hw⟩
      exact fi ((hf _ _).mp ew) ▸ hw
    · exact fun hx => ⟨z, hz, (hf _ _).mpr rfl, hx⟩
  have uniq : ∀ z w, Good r v z → Good r v w → Same r z w → z = w := by
    intro z w hz hw e
    rcases hext z w e with hzw | ⟨-, ez⟩
    · exact hzw
    · exact (hz ez).trans (hw (fun x => (e x).symm.trans (ez x))).symm
  refine ⟨?_, ?_, fun _ => hInf⟩
  · intro p hp
    by_cases ep : ∃ x, p x
    · obtain ⟨z, hz⟩ := h.comp p (translate v g hp) ep
      by_cases ez : Same r z v
      · exact ⟨f v, fun x => (atF v (fun _ => rfl) x).trans ((ez x).symm.trans (hz x))⟩
      · exact ⟨f z, fun x => (atF z (fun e => (ez e).elim) x).trans (hz x)⟩
    · refine ⟨b, fun x => ⟨?_, fun hx => (ep ⟨x, hx⟩).elim⟩⟩
      rintro ⟨z, -, e, -⟩
      exact (miss z ((hf _ _).mp e)).elim
  · intro a c hac
    by_cases ha : ∃ x, New r v g x a
    · obtain ⟨x, hx⟩ := ha
      obtain ⟨w, hw, ew, -⟩ := (hac x).mp hx
      obtain ⟨z, hz, ez, -⟩ := hx
      have ea := (hf z a).mp ez
      have ec := (hf w c).mp ew
      subst a c
      exact Or.inl (congrArg f (uniq z w hz hw fun t =>
        (atF z hz t).symm.trans ((hac t).trans (atF w hw t))))
    · cases hu : u with
      | true => exact Or.inr ⟨rfl, ha⟩
      | false =>
        have noPre : ∀ y, (¬ ∃ x, New r v g x y) → ¬ ∃ z, Edge r g z y := by
          rintro y hy ⟨z, ez⟩
          obtain ⟨x, hx⟩ := h.inhabited z
          have hz : Good r v z := fun e =>
            (hext z v e).resolve_right (fun q => Bool.false_ne_true (hu.symm.trans q.1))
          exact hy ⟨x, z, hz, ez, hx⟩
        exact Or.inl (gap hu a c (noPre a ha)
          (noPre c (fun ⟨x, hx⟩ => ha ⟨x, (hac x).mpr hx⟩)))

open Encoding in
theorem interpret (u : Bool) (inf : ∀ (A : Type) (r : Rel A), Minus r u → ∃ g, Shift r g) :
    Interprets u := by
  refine ⟨guardF u, bodyF, ?_⟩
  intro A r h
  constructor
  · obtain ⟨v, hv⟩ := h.ext
    have gap : ∃ g, Shift r g ∧ (u = false → ∀ a b, (¬ ∃ x, Edge r g x a) →
        (¬ ∃ x, Edge r g x b) → a = b) := by
      cases u with
      | false =>
        obtain ⟨g, hg, hg'⟩ := oneGap h (inf A r h)
        exact ⟨g, hg, fun _ => hg'⟩
      | true =>
        obtain ⟨g, hg⟩ := inf A r h
        exact ⟨g, hg, fun e => nomatch e⟩
    obtain ⟨g, hg, hg'⟩ := gap
    let s : ℕ → A := fun k => if k = 2 then v else g
    refine ⟨s, (guardEval r s u).mpr ?_⟩
    have ok : Guard r u v g := ⟨hv, hg, hg'⟩
    simpa [s] using ok
  · intro s hs
    have e : (fun x y => bodyF.eval r (Function.update (Function.update s 0 x) 1 y)) =
        New r (s 2) (s 3) := by
      funext x y
      exact propext (bodyEval r s x y)
    rw [e]
    exact newFull h ((guardEval r s u).mp hs)
end NF

end OMA.S_mo_440173

open OMA.S_mo_440173

theorem OMA.solution : type_of% @OMA.S_mo_440173.main := by
  constructor
  · apply NF.interpret
    intro A r h
    by_contra no
    exact NF.colorFalse h (NF.laws0 h no)
  · exact NF.interpret true (fun _ _ h => h.inf rfl)
