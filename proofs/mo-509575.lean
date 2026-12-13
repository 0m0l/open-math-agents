import OMAStatements.S_mo_509575

open OMA.S_mo_509575

namespace OMA.P_mo_509575

variable {D V : Type} {M : Str D} {u : Bool}

def allF (p : F (Option V)) : F V := .neg (.ex (.neg p))
def impF (p q : F V) : F V := .neg (.conj p (.neg q))
def iffF (p q : F V) : F V := .conj (impF p q) (impF q p)
def orF (p q : F V) : F V := .neg (.conj (.neg p) (.neg q))

@[simp] theorem evAll (p : F (Option V)) (v : V → D) :
    eval M (allF p) v ↔ ∀ x, eval M p (env x v) := by
  classical simp [allF, eval]
@[simp] theorem evImp (p q : F V) (v : V → D) :
    eval M (impF p q) v ↔ (eval M p v → eval M q v) := by
  classical simp [impF, eval]
@[simp] theorem evIff (p q : F V) (v : V → D) :
    eval M (iffF p q) v ↔ (eval M p v ↔ eval M q v) := by
  simp [iffF, eval, iff_iff_implies_and_implies]
@[simp] theorem evOr (p q : F V) (v : V → D) :
    eval M (orF p q) v ↔ (eval M p v ∨ eval M q v) := by
  classical
  simp only [orF, eval]
  tauto

def ltF (a b : V) : F V :=
  .ex (.ex (.conj (.neg (.num (some none))) (.conj (.neg (.num none))
    (.conj (.conj
      (allF (impF (.mem none (some (some none))) (.mem none (some none))))
      (.ex (.conj (.mem none (some none)) (.neg (.mem none (some (some none)))))))
      (.conj (.size (some none) (some (some a))) (.size none (some (some b))))))))

@[simp] theorem evLt (a b : V) (v : V → D) :
    eval M (ltF a b) v ↔ Lt M (v a) (v b) := by
  simp [ltF, eval, env, Lt, Proper]

def Bounded (X : D) := ∃ b, M.num b ∧ ∀ y, M.mem y X → ¬ Lt M b y

def boundF (X : V) : F V :=
  .ex (.conj (.num none) (allF (impF (.mem none (some (some X)))
    (.neg (ltF (some none) none)))))

@[simp] theorem evBound (X : V) (v : V → D) :
    eval M (boundF X) v ↔ Bounded (M := M) (v X) := by
  simp [boundF, eval, env, Bounded]

theorem trans (h : Models u M) {a b c : D} (hab : Lt M a b) (hbc : Lt M b c) :
    Lt M a c := by
  obtain ⟨Y,X,hY,hX,hYX,hy,hx⟩ := hbc
  obtain ⟨Z,hZ,hZY,hz⟩ := h.actuation Y a hY (hy ▸ hab)
  obtain ⟨w,hw,hn⟩ := hYX.2
  exact ⟨Z,X,hZ,hX,⟨fun y hy' => hYX.1 y (hZY.1 y hy'), w,hw,fun hz' => hn (hZY.1 w hz')⟩,hz,hx⟩

theorem total (h : Models u M) {a b : D} (ha : M.num a) (hb : M.num b) :
    a = b ∨ Lt M a b ∨ Lt M b a := by
  classical
  by_cases ab : Lt M a b
  · exact Or.inr (Or.inl ab)
  let p : F (Option D) := orF (.eq none (some a)) (.eq none (some b))
  obtain ⟨X,hX,_⟩ := h.comprehension a ha p
  have hm : ∀ y, M.mem y X ↔ M.num y ∧ ¬ Lt M a y ∧ (y = a ∨ y = b) := by
    intro y
    simpa [p, eval, env] using hX.2 y
  have ma : M.mem a X := (hm a).2 ⟨ha,h.irreflexive a,Or.inl rfl⟩
  have mb : M.mem b X := (hm b).2 ⟨hb,ab,Or.inr rfl⟩
  obtain ⟨y,hy,hle⟩ := h.order X ⟨a,ma⟩
  rcases ((hm y).1 hy).2.2 with rfl | rfl
  · exact (hle b mb).elim Or.inl (fun e => Or.inr (Or.inl e))
  · exact (hle a ma).elim (fun e => Or.inl e.symm) (fun e => Or.inr (Or.inr e))

theorem least (h : Models u M) (p : F (Option D)) (P : D → Prop)
    (hp : ∀ y, eval M p (env y id) ↔ P y)
    (hex : ∃ y, M.num y ∧ P y) :
    ∃ y, M.num y ∧ P y ∧ ∀ z, M.num z → P z → Le M y z := by
  obtain ⟨b,hb,hpb⟩ := hex
  obtain ⟨X,hX,_⟩ := h.comprehension b hb p
  have mb : M.mem b X := (hX.2 b).2 ⟨hb,h.irreflexive b,(hp b).2 hpb⟩
  obtain ⟨y,hy,hle⟩ := h.order X ⟨b,mb⟩
  obtain ⟨ny,_,py⟩ := (hX.2 y).1 hy
  refine ⟨y,ny,(hp y).1 py,?_⟩
  intro z nz pz
  by_cases hz : Lt M b z
  · rcases hle b mb with e | e
    · exact Or.inr (e ▸ hz)
    · exact Or.inr (trans h e hz)
  · exact hle z ((hX.2 z).2 ⟨nz,hz,(hp z).2 pz⟩)

theorem proper_lt (hY : ¬ M.num Y) (hX : ¬ M.num X) (hp : Proper M Y X) :
    Lt M (M.size Y) (M.size X) := ⟨Y,X,hY,hX,hp,rfl,rfl⟩

def Tail (X t Y : D) := ¬ M.num Y ∧ ∀ z, M.mem z Y ↔ M.mem z X ∧ ¬ Lt M z t

def tailSizeF (X : V) (a : V) : F V :=
  .ex (.ex (.conj (.mem (some none) (some (some X)))
    (.conj (.neg (.num none)) (.conj (.size none (some (some a)))
      (allF (iffF (.mem none (some none))
        (.conj (.mem none (some (some (some X)))) (.neg (ltF none (some (some none)))))))))))

@[simp] theorem evTailSize (X a : V) (v : V → D) :
    eval M (tailSizeF X a) v ↔
      ∃ t Y, M.mem t (v X) ∧ ¬ M.num Y ∧ M.size Y = v a ∧
        (∀ z, M.mem z Y ↔ M.mem z (v X) ∧ ¬ Lt M z t) := by
  simp [tailSizeF, eval, env]

theorem tail_exists (h : Models u M) {X : D} (hb : Bounded (M := M) X) (t : D) :
    ∃ Y, Tail (M := M) X t Y := by
  obtain ⟨b,nb,hb⟩ := hb
  let p : F (Option D) := .conj (.mem none (some X)) (.neg (ltF none (some t)))
  obtain ⟨Y,hY,_⟩ := h.comprehension b nb p
  refine ⟨Y,hY.1,?_⟩
  intro z
  have hz := hY.2 z
  simp [p, eval, env] at hz
  exact hz.trans ⟨fun e => e.2.2, fun e => ⟨(h.typed z X e.1).1,hb z e.1,e⟩⟩

theorem max_exists (h : Models u M) {X : D} (hb : Bounded (M := M) X)
    (hne : ∃ t, M.mem t X) :
    ∃ t, M.mem t X ∧ ∀ z, M.mem z X → ¬ Lt M t z := by
  classical
  by_contra hn
  push_neg at hn
  let P := fun a => ∃ t Y, M.mem t X ∧ ¬ M.num Y ∧ M.size Y = a ∧
    ∀ z, M.mem z Y ↔ M.mem z X ∧ ¬ Lt M z t
  obtain ⟨t,ht⟩ := hne
  obtain ⟨Y,hy,hm⟩ := tail_exists h hb t
  obtain ⟨a,na,⟨s,Z,hs,hz,hza,hzm⟩,hle⟩ :=
    least h (tailSizeF (some X) none) P (by intro y; simp [P, env])
      ⟨M.size Y,h.sizeType Y,t,Y,ht,hy,rfl,hm⟩
  obtain ⟨r,hr,hsr⟩ := hn s hs
  obtain ⟨W,hw,hwm⟩ := tail_exists h hb r
  have hp : Proper M W Z := by
    refine ⟨?_,s,(hzm s).2 ⟨hs,h.irreflexive s⟩,?_⟩
    · intro x hx
      obtain ⟨hx,hxr⟩ := (hwm x).1 hx
      exact (hzm x).2 ⟨hx,fun hxs => hxr (trans h hxs hsr)⟩
    · exact fun hm' => ((hwm s).1 hm').2 hsr
  have hl : Lt M (M.size W) a := hza ▸ proper_lt hw hz hp
  rcases hle (M.size W) (h.sizeType W) ⟨r,W,hr,hw,rfl,hwm⟩ with e | e
  · exact h.irreflexive a (e ▸ hl)
  · exact h.irreflexive a (trans h e hl)

def unboundSizeF (a : V) : F V :=
  .ex (.conj (.neg (.num none)) (.conj (.size none (some a)) (.neg (boundF none))))

theorem all_bounded (h : Models u M) {X : D} (hx : ¬ M.num X) :
    Bounded (M := M) X := by
  classical
  by_contra hn
  let P := fun a => ∃ Y, ¬ M.num Y ∧ M.size Y = a ∧ ¬ Bounded (M := M) Y
  obtain ⟨a,na,⟨Y,hy,hya,hu⟩,hmin⟩ :=
    least h (unboundSizeF none) P (by intro y; simp [P, unboundSizeF, eval, env])
      ⟨M.size X,h.sizeType X,X,hx,rfl,hn⟩
  have unb : ∀ b, M.num b → ∃ z, M.mem z Y ∧ Lt M b z := by
    simpa [Bounded, not_exists, not_and, not_forall] using hu
  have lower : ∀ Z, ¬ M.num Z → Lt M (M.size Z) a → Bounded (M := M) Z := by
    intro Z hz hl
    by_contra hnb
    rcases hmin (M.size Z) (h.sizeType Z) ⟨Z,hz,rfl,hnb⟩ with e | e
    · exact h.irreflexive a (e ▸ hl)
    · exact h.irreflexive a (trans h e hl)
  obtain ⟨E,hE,_⟩ := h.comprehension a na (.neg (.eq none none))
  have hempty : ∀ z, ¬ M.mem z E := by
    intro z
    simpa [eval, env] using hE.2 z
  obtain ⟨z,hz,_⟩ := unb a na
  have el : Lt M (M.size E) a := hya ▸ proper_lt hE.1 hy
    ⟨fun w hw => (hempty w hw).elim,z,hz,hempty z⟩
  obtain ⟨A,hA,_⟩ := h.comprehension a na (ltF none (some a))
  have am : ∀ z, M.mem z A ↔ M.num z ∧ Lt M z a := by
    intro z
    have q := hA.2 z
    simp only [evLt, env, Option.elim_none, Option.elim_some, id_eq] at q
    exact q.trans ⟨fun e => ⟨e.1,e.2.2⟩,fun e =>
      ⟨e.1,fun ha => h.irreflexive a (trans h ha e.2),e.2⟩⟩
  obtain ⟨b,hb,hmax⟩ := max_exists h ⟨a,na,fun z hz => (hA.2 z).1 hz |>.2.1⟩
    ⟨M.size E,(am _).2 ⟨h.sizeType E,el⟩⟩
  obtain ⟨Z,hz,hZY,hzb⟩ := h.actuation Y b hy (hya ▸ (am b).1 hb |>.2)
  have zl : Lt M (M.size Z) a := hya ▸ proper_lt hz hy hZY
  obtain ⟨c,nc,hc⟩ := lower Z hz zl
  obtain ⟨w,hw,hcw⟩ := unb c nc
  obtain ⟨T,hT,_⟩ := h.comprehension w (h.typed w Y hw).1 (.mem none (some Y))
  have tm : ∀ z, M.mem z T ↔ M.mem z Y ∧ ¬ Lt M w z := by
    intro z
    have q := hT.2 z
    simp [eval, env] at q
    exact q.trans ⟨fun e => ⟨e.2.2,e.2.1⟩,fun e => ⟨(h.typed z Y e.1).1,e.2,e.1⟩⟩
  have hZT : Proper M Z T := ⟨fun z hz' => (tm z).2 ⟨hZY.1 z hz',
    fun h' => hc z hz' (trans h hcw h')⟩,w,(tm w).2 ⟨hw,h.irreflexive w⟩,
    fun h' => hc w h' hcw⟩
  obtain ⟨v,hv,hwv⟩ := unb w (h.typed w Y hw).1
  have hTY : Proper M T Y := ⟨fun z hz' => ((tm z).1 hz').1,v,hv,
    fun h' => ((tm v).1 h').2 hwv⟩
  have bt : Lt M b (M.size T) := hzb ▸ proper_lt hz hT.1 hZT
  have ta : Lt M (M.size T) a := hya ▸ proper_lt hT.1 hy hTY
  exact hmax _ ((am _).2 ⟨h.sizeType T,ta⟩) bt

theorem ext_sets (h : Models true M) {X Y : D} (hx : ¬ M.num X) (hy : ¬ M.num Y)
    (hm : ∀ z, M.mem z X ↔ M.mem z Y) : X = Y := by
  obtain ⟨b,nb,hb⟩ := all_bounded h hx
  obtain ⟨T,_,hu⟩ := h.comprehension b nb (.mem none (some X))
  have cx : Cut M b (.mem none (some X)) X := ⟨hx,fun z => by
    simp [eval,env]
    exact ⟨fun e => ⟨(h.typed z X e).1,hb z e,e⟩,fun e => e.2.2⟩⟩
  have cy : Cut M b (.mem none (some X)) Y := ⟨hy,fun z => (hm z).symm.trans (cx.2 z)⟩
  exact (hu rfl X cx).trans (hu rfl Y cy).symm

abbrev Carrier := Nat ⊕ (Finset Nat × Bool)

def model : Str Carrier where
  num x := match x with | .inl _ => True | .inr _ => False
  mem x y := match x,y with | .inl n,.inr (s,_) => n ∈ s | _,_ => False
  size x := match x with | .inl n => .inl n | .inr (s,_) => .inl s.card

@[simp] theorem numL (n : Nat) : model.num (.inl n) := trivial
@[simp] theorem notNumR (s : Finset Nat) (b : Bool) : ¬ model.num (.inr (s,b)) := id

theorem lt_model {a b : Carrier} :
    Lt model a b ↔ ∃ i j : Nat, a = .inl i ∧ b = .inl j ∧ i < j := by
  constructor
  · rintro ⟨Y,X,hY,hX,hp,rfl,rfl⟩
    rcases Y with i | ⟨s,d⟩
    · exact (hY trivial).elim
    rcases X with j | ⟨t,e⟩
    · exact (hX trivial).elim
    have hs : s ⊆ t := fun x hx => hp.1 (.inl x) hx
    obtain ⟨z,hz,hn⟩ := hp.2
    rcases z with z | z
    · exact ⟨s.card,t.card,rfl,rfl,Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨hs,fun e => hn (e ▸ hz)⟩)⟩
    · exact False.elim hz
  · rintro ⟨i,j,rfl,rfl,hij⟩
    refine ⟨.inr (Finset.range i,false),.inr (Finset.range j,false),by simp,by simp,⟨?_,?_⟩,?_,?_⟩
    · intro x hx
      cases x with
      | inl n => exact Finset.range_mono hij.le hx
      | inr z => exact False.elim hx
    · exact ⟨.inl i,Finset.mem_range.mpr hij,fun h => Nat.lt_irrefl i (Finset.mem_range.mp h)⟩
    · simp [model]
    · simp [model]

theorem model_ok : Models false model := by
  classical
  refine ⟨⟨.inl 0,trivial⟩,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x X hx
    cases x <;> cases X <;> simp_all [model]
  · intro x
    cases x with | inl n => trivial | inr p => rcases p with ⟨s,b⟩; trivial
  · intro x hx
    cases x <;> simp_all [model]
  · intro n hn
    cases n with
    | inl n => exact ⟨.inr (Finset.range n,false),by simp,by simp [model]⟩
    | inr p => exact False.elim hn
  · intro n hn p
    cases n with
    | inr x => exact False.elim hn
    | inl n =>
      let s := (Finset.range (n+1)).filter (fun i => eval model p (env (.inl i) id))
      refine ⟨.inr (s,false),⟨by simp,?_⟩,by simp⟩
      intro y
      cases y with
      | inl i =>
        change i ∈ s ↔ True ∧ ¬ Lt model (.inl n) (.inl i) ∧ _
        simp [s, lt_model, Nat.lt_succ_iff, Nat.not_lt]
      | inr x => simp [model]
  · intro n hn
    obtain ⟨i,j,hi,hj,hij⟩ := lt_model.mp hn
    have he : i = j := Sum.inl.inj (hi.symm.trans hj)
    exact (Nat.lt_irrefl i) (by simpa [← he] using hij)
  · intro X a hx hl
    rcases X with n | ⟨s,b⟩
    · exact False.elim (hx trivial)
    obtain ⟨i,j,rfl,hj,hij⟩ := lt_model.mp hl
    have hi : i < s.card := by simpa [model] using (Sum.inl.inj hj ▸ hij)
    obtain ⟨t,ht,hcard⟩ := Finset.exists_subset_card_eq hi.le
    obtain ⟨z,hzs,hzt⟩ := Finset.exists_mem_notMem_of_card_lt_card (hcard ▸ hi : t.card < s.card)
    refine ⟨.inr (t,false),by simp,⟨?_,.inl z,hzs,hzt⟩,by simp [model,hcard]⟩
    intro y hy
    cases y with | inl n => exact ht hy | inr p => exact False.elim hy
  · intro X hex
    rcases X with n | ⟨s,b⟩
    · obtain ⟨y,hy⟩ := hex
      cases y <;> exact False.elim hy
    have hs : s.Nonempty := by
      obtain ⟨y,hy⟩ := hex
      cases y with | inl n => exact ⟨n,hy⟩ | inr p => exact False.elim hy
    refine ⟨.inl (s.min' hs),Finset.min'_mem s hs,?_⟩
    intro z hz
    cases z with
    | inr p => exact False.elim hz
    | inl n =>
      rcases lt_or_eq_of_le (Finset.min'_le s n hz) with hl | he
      · exact Or.inr (lt_model.mpr ⟨_,_,rfl,rfl,hl⟩)
      · exact Or.inl (congrArg Sum.inl he)

def Auto (M : Str D) (e : D ≃ D) :=
  (∀ x, M.num (e x) ↔ M.num x) ∧
  (∀ x y, M.mem (e x) (e y) ↔ M.mem x y) ∧
  (∀ x, M.size (e x) = e (M.size x))

theorem eval_auto (e : D ≃ D) (h : Auto M e) {V : Type} (p : F V) (v : V → D) :
    eval M p (fun i => e (v i)) ↔ eval M p v := by
  induction p with
  | eq x y => simp [eval]
  | num x => exact h.1 _
  | mem x y => exact h.2.1 _ _
  | size x n => simp [eval,h.2.2]
  | neg p ih => simpa [eval] using not_congr (ih v)
  | conj p q ihp ihq => simpa [eval] using and_congr (ihp v) (ihq v)
  | ex p ih =>
    simp only [eval]
    constructor
    · rintro ⟨x,hx⟩
      refine ⟨e.symm x,(ih (env (e.symm x) v)).1 ?_⟩
      convert hx using 2
      rename_i i
      cases i <;> simp [env]
    · rintro ⟨x,hx⟩
      refine ⟨e x,?_⟩
      convert (ih (env x v)).2 hx using 2
      rename_i i
      cases i <;> rfl

theorem auto_defines {N : Str D} {v : View} (hd : Defines v M N)
    (e : D ≃ D) (he : Auto M e) : Auto N e := by
  refine ⟨?_,?_,?_⟩
  · intro x
    exact (hd.1 (e x)).trans ((eval_auto e he v.numbers (fun _ => x)).trans (hd.1 x).symm)
  · intro x y
    rw [hd.2.1,hd.2.1]
    simpa only [apply_ite] using eval_auto e he v.members (fun b => if b then y else x)
  · intro x
    apply (hd.2.2 _ _).2
    have h := (eval_auto e he v.sizes (fun b => if b then N.size x else x)).2 ((hd.2.2 _ _).1 rfl)
    simpa only [apply_ite] using h

theorem auto_lt (e : D ≃ D) (he : Auto M e) {a b : D} (hab : Lt M a b) :
    Lt M (e a) (e b) := by
  obtain ⟨Y,X,hy,hx,hp,hya,hxb⟩ := hab
  obtain ⟨w,hw,hn⟩ := hp.2
  refine ⟨e Y,e X,fun h => hy ((he.1 Y).1 h),fun h => hx ((he.1 X).1 h),
    ⟨?_,e w,(he.2.1 w X).2 hw,fun h => hn ((he.2.1 w Y).1 h)⟩,
    by rw [he.2.2,hya],by rw [he.2.2,hxb]⟩
  intro z hz
  obtain ⟨t,rfl⟩ := e.surjective z
  exact (he.2.1 t X).2 (hp.1 t ((he.2.1 t Y).1 hz))

theorem no_swap (h : Models true M) {a b : D} (hne : a ≠ b)
    (e : D ≃ D) (he : Auto M e) (ha : e a = b) (hb : e b = a)
    (hf : ∀ x, x ≠ a → x ≠ b → e x = x) : False := by
  by_cases na : M.num a
  · have nb : M.num b := ha ▸ (he.1 a).2 na
    rcases total h na nb with eq | ab | ba
    · exact hne eq
    · have l := auto_lt e he ab
      rw [ha,hb] at l
      exact h.irreflexive a (trans h ab l)
    · have l := auto_lt e he ba
      rw [ha,hb] at l
      exact h.irreflexive a (trans h l ba)
  · have nb : ¬ M.num b := fun h' => na ((he.1 a).1 (ha.symm ▸ h'))
    apply hne (ext_sets h na nb ?_)
    intro z
    by_cases nz : M.num z
    · have ez := hf z (fun eq => na (eq ▸ nz)) (fun eq => nb (eq ▸ nz))
      simpa only [ez,ha] using (he.2.1 z a).symm
    · exact ⟨fun m => (nz (h.typed z a m).1).elim,fun m => (nz (h.typed z b m).1).elim⟩

def aa : Carrier := .inr (∅,false)
def bb : Carrier := .inr (∅,true)

theorem ab_ne : aa ≠ bb := by decide

theorem swap_auto : Auto model (Equiv.swap aa bb) := by
  classical
  have one : ∀ x : Carrier, (Equiv.swap aa bb) x = x ∨
      (x = aa ∧ (Equiv.swap aa bb) x = bb) ∨ (x = bb ∧ (Equiv.swap aa bb) x = aa) := by
    intro x
    by_cases ha : x = aa
    · subst x; simp
    by_cases hb : x = bb
    · subst x; simp
    exact Or.inl (Equiv.swap_apply_of_ne_of_ne ha hb)
  refine ⟨?_,?_,?_⟩
  · intro x
    rcases one x with hx | ⟨rfl,hx⟩ | ⟨rfl,hx⟩ <;> rw [hx] <;> simp [aa,bb,model]
  · intro x y
    rcases one x with hx | ⟨rfl,hx⟩ | ⟨rfl,hx⟩ <;>
      rcases one y with hy | ⟨rfl,hy⟩ | ⟨rfl,hy⟩ <;>
      simp only [hx,hy] <;> try rfl
    all_goals try cases x
    all_goals try cases y
    all_goals simp [aa,bb,model]
  · intro x
    have fix : ∀ n : Nat, Equiv.swap aa bb (.inl n) = .inl n := fun n =>
      Equiv.swap_apply_of_ne_of_ne (by simp [aa]) (by simp [bb])
    rcases one x with hx | ⟨rfl,hx⟩ | ⟨rfl,hx⟩
    · rw [hx]
      cases x with | inl n => exact (fix n).symm | inr p => exact (fix p.1.card).symm
    · rw [hx]; exact (fix 0).symm
    · rw [hx]; exact (fix 0).symm

end OMA.P_mo_509575

open OMA.P_mo_509575

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_509575.main) := by
  classical
  rintro ⟨u,v,h,_⟩
  obtain ⟨N,hn,hd,_⟩ := h Carrier model model_ok
  exact no_swap hn ab_ne (Equiv.swap aa bb) (auto_defines hd _ swap_auto)
    (Equiv.swap_apply_left _ _) (Equiv.swap_apply_right _ _)
    (fun _ => Equiv.swap_apply_of_ne_of_ne)
