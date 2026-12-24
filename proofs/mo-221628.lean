import OMAStatements.S_mo_221628
import Mathlib

-- Problem: mo-221628
-- Upstream: https://mathoverflow.net/questions/221628
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_221628
open OMA.S_mo_221628
variable {M N : OrdinalModel}

lemma chain {a b c : M.Ord} (h : M.lt a b) (k : M.le b c) : M.lt a c :=
  k.elim (M.lt_trans h) (fun e => e ▸ h)

lemma reflectLT (e : OrdinalEmbedding M N) {a b} (h : N.lt (e.toFun a) (e.toFun b)) :
    M.lt a b := by
  rcases M.lt_trichotomy a b with t|t|t
  · exact t
  · subst b; exact (N.lt_irrefl _ h).elim
  · exact (N.lt_irrefl _ (N.lt_trans h (e.map_lt t))).elim

lemma inj (e : OrdinalEmbedding M N) : Function.Injective e.toFun := by
  intro a b h
  rcases M.lt_trichotomy a b with t|t|t
  · have u := e.map_lt t
    rw [h] at u
    exact (N.lt_irrefl _ u).elim
  · exact t
  · have u := e.map_lt t
    rw [h] at u
    exact (N.lt_irrefl _ u).elim

lemma limitMap (e : OrdinalEmbedding M N) {l} (h : M.IsLimit l) :
    N.IsLimit (e.toFun l) := by
  constructor
  · exact fun t => h.1 (inj e (t.trans e.map_zero.symm))
  intro a ha
  have t := N.lt_succ a
  rw [← ha] at t
  obtain ⟨b, _, rfl⟩ := e.downward_closed _ _ t
  exact h.2 b (inj e (ha.trans (e.map_succ b).symm))

lemma limEq (e : OrdinalEmbedding M N) {X Y : Type} {r : X → X → Prop}
    {s : Y → Y → Prop} (g : X → Y) (gm : ∀ {a b}, r a b → s (g a) (g b))
    (tri : ∀ a b, s a b ∨ a = b ∨ s b a)
    (asym : ∀ {a b}, s a b → ¬ s b a)
    (irr : ∀ a, ¬ s a a) (down : ∀ a y, s y (g a) → ∃ b, r b a ∧ g b = y)
    {l f F v w} (p : IsLimInf M r l f v) (q : IsLimInf N s (e.toFun l) F w)
    (eq : ∀ t, M.lt t l → g (f t) = F (e.toFun t)) : g v = w := by
  rcases tri (g v) w with h|h|h
  · obtain ⟨a, ha, u⟩ := q.1 _ h
    obtain ⟨b,hb,rfl⟩ := e.downward_closed _ _ ha
    obtain ⟨t,bt,tl,z⟩ := p.2 b hb
    have d := u (e.toFun t) (bt.imp e.map_lt (congrArg _)) (e.map_lt tl)
    rw [← eq t tl] at d
    rcases z with z|z
    · exact (asym d (gm z)).elim
    · rw [z] at d; exact (irr _ d).elim
  · exact h
  · obtain ⟨b,hb,rfl⟩ := down _ _ h
    obtain ⟨a,ha,u⟩ := p.1 b hb
    obtain ⟨y,ay,yl,z⟩ := q.2 _ (e.map_lt ha)
    obtain ⟨t,tl,rfl⟩ := e.downward_closed _ _ yl
    have d := gm (u t (ay.imp (fun h => reflectLT e h) (fun h => inj e h)) tl)
    rw [eq t tl] at d
    rcases z with z|z
    · exact (asym d z).elim
    · rw [z] at d; exact (irr _ d).elim

lemma limSame (e : OrdinalEmbedding M N) {X : Type} {r : X → X → Prop}
    (tri : ∀ a b, r a b ∨ a = b ∨ r b a)
    (asym : ∀ {a b}, r a b → ¬ r b a)
    (irr : ∀ a, ¬ r a a)
    {l f F v w} (p : IsLimInf M r l f v) (q : IsLimInf N r (e.toFun l) F w)
    (eq : ∀ t, M.lt t l → f t = F (e.toFun t)) : v = w :=
  limEq e id (fun h => h) tri asym irr (fun _ y h => ⟨y,h,rfl⟩) p q eq

lemma predUnique {a b : N.Ord} (h : N.succ a = N.succ b) : a = b := by
  have aux : ∀ x y, N.lt x y → N.succ x ≠ N.succ y := by
    intro x y lt eq
    have t := N.lt_succ y
    rw [← eq] at t
    exact N.lt_irrefl _ (chain t (Or.symm (N.succ_le_of_lt lt)))
  exact (N.lt_trichotomy a b).resolve_left (fun t => aux _ _ t h) |>.resolve_right
    (fun t => aux _ _ t h.symm)

lemma move (e : OrdinalEmbedding M N) {d a b c}
    (p : MoveHead M d a b) (q : MoveHead N d (e.toFun a) c) : e.toFun b = c := by
  cases d <;> simp only [MoveHead] at p q
  · rcases p with ⟨x,h,rfl⟩|⟨h,rfl⟩
    · rw [h,e.map_succ] at q
      rcases q with ⟨y,t,rfl⟩|⟨t,_⟩
      · exact predUnique t
      · exact (t _ rfl).elim
    · rcases q with ⟨y,t,_⟩|⟨_,rfl⟩
      · have u := N.lt_succ y
        rw [← t] at u
        obtain ⟨x,_,rfl⟩ := e.downward_closed _ _ u
        exact (h x (inj e (t.trans (e.map_succ x).symm))).elim
      · exact e.map_zero
  · rw [p,q]
  · rw [p,q,e.map_succ]

lemma compareRuns (e : OrdinalEmbedding M N) {P Q : OTMProgram} {i H K}
    (p : OTMKleeneT M P i H) (q : OTMKleeneT N Q (e.toFun i) K)
    (k : Nat → Nat) (fixk : ∀ a, a < P.numStates → k a = a)
    (init : k 0 = 0)
    (step : ∀ a b, a < P.numStates →
      Q.step a b = { P.step a b with nextState := k (P.step a b).nextState })
    (t : M.Ord) (ht : M.le t H.haltTime) (kt : N.le (e.toFun t) K.haltTime) :
    k (H.state t) = K.state (e.toFun t) ∧ e.toFun (H.head t) = K.head (e.toFun t) ∧
    ∀ x, H.tape t x = K.tape (e.toFun t) (e.toFun x) := by
  induction t using M.wf.induction with
  | h t ih =>
    by_cases z : t = M.zero
    · subst t
      rw [e.map_zero,p.1,q.1,init,p.2.1,q.2.1,e.map_zero]
      refine ⟨rfl,rfl,fun x => ?_⟩
      simp only [Bool.eq_iff_iff,p.2.2.1,q.2.2.1,(inj e).eq_iff]
    have prev := fun a (h : M.lt a t) =>
      ih a h (.inl (chain h ht)) (.inl (chain (e.map_lt h) kt))
    by_cases u : ∃ a, t = M.succ a
    · obtain ⟨a,rfl⟩ := u
      have ha := M.lt_succ a
      have ah := chain ha ht
      have work := p.2.2.2.1 a ah
      obtain ⟨s,d,f⟩ := prev a ha
      rw [fixk _ work] at s
      obtain ⟨ps,pd,pw,pf⟩ := p.2.2.2.2.2.1 a ah
      obtain ⟨qs,qd,qw,qf⟩ := q.2.2.2.2.2.1 _ (chain (e.map_lt ha) kt)
      rw [← s,← d,← f,step _ _ work] at qs qd qw
      rw [e.map_succ,ps,qs]
      refine ⟨rfl,move e pd qd,fun x => ?_⟩
      by_cases hx : x = H.head a
      · subst x; rw [pw,qw]
      · rw [pf x hx,qf _ (by rw [← d]; exact (inj e).ne hx),f]
    have l : M.IsLimit t := ⟨z,fun a h => u ⟨a,h⟩⟩
    obtain ⟨ps,pd,pf⟩ := p.2.2.2.2.2.2 t l ht
    obtain ⟨qs,qd,qf⟩ := q.2.2.2.2.2.2 _ (limitMap e l) kt
    have work : H.state t < P.numStates := by
      by_contra! h
      have pos : 0 < P.numStates :=
        lt_of_le_of_lt (Nat.zero_le _) (p.2.2.2.1 _ (chain ((M.zero_le t).resolve_left z) ht))
      obtain ⟨a,ha,v⟩ := ps.1 (P.numStates - 1) (show P.numStates - 1 < H.state t by omega)
      have va : P.numStates - 1 < H.state a := v a (.inr rfl) ha
      have := p.2.2.2.1 a (chain ha ht)
      omega
    rw [fixk _ work]
    refine ⟨limSame e Nat.lt_trichotomy Nat.lt_asymm Nat.lt_irrefl ps qs ?_,
      limEq e e.toFun e.map_lt N.lt_trichotomy
        (fun h g => N.lt_irrefl _ (N.lt_trans h g)) N.lt_irrefl e.downward_closed pd qd
        (fun a h => (prev a h).2.1),fun x => ?_⟩
    · intro a h
      exact (fixk _ (p.2.2.2.1 _ (chain h ht))).symm.trans (prev a h).1
    · exact limSame e (by intro a b; cases a <;> cases b <;> simp [BoolLt])
        (by unfold BoolLt; grind) (by unfold BoolLt; grind) (pf x) (qf _)
        (fun a h => (prev a h).2.2 x)

def ident (M : OrdinalModel) : OrdinalEmbedding M M :=
  ⟨id,rfl,fun _ => rfl,fun h => h,fun _ y h => ⟨y,h,rfl⟩⟩

lemma uniqueRun (e : OrdinalEmbedding M N) {P i H K}
    (p : OTMKleeneT M P i H) (q : OTMKleeneT N P (e.toFun i) K) :
    e.toFun H.haltTime = K.haltTime ∧
    ∀ t, M.le t H.haltTime →
    H.state t = K.state (e.toFun t) ∧ e.toFun (H.head t) = K.head (e.toFun t) ∧
    ∀ x, H.tape t x = K.tape (e.toFun t) (e.toFun x) := by
  have cmp := compareRuns e p q id (fun _ _ => rfl) rfl (fun _ _ _ => rfl)
  have eq : e.toFun H.haltTime = K.haltTime := by
    rcases N.lt_trichotomy (e.toFun H.haltTime) K.haltTime with h|h|h
    · have a := q.2.2.2.1 _ h
      rw [← (cmp _ (.inr rfl) (.inl h)).1] at a
      exact (Nat.not_lt_of_ge p.2.2.2.2.1 a).elim
    · exact h
    · obtain ⟨t,ht,eq⟩ := e.downward_closed _ _ h
      have a := (cmp _ (.inl ht) (.inr eq)).1
      have b := p.2.2.2.1 _ ht
      change H.state t = _ at a
      rw [a,eq] at b
      exact (Nat.not_lt_of_ge q.2.2.2.2.1 b).elim
  exact ⟨eq,fun t h => cmp t h (by rw [← eq]; exact h.imp e.map_lt (congrArg _))⟩

def modifyP (P : OTMProgram) (m : Nat) (k : Nat → Nat) : OTMProgram :=
  ⟨m,fun a b => if a < P.numStates then
    { P.step a b with nextState := k (P.step a b).nextState } else ⟨b,.stay,a⟩⟩

lemma mapped {P : OTMProgram} {i H} (p : OTMKleeneT M P i H)
    (m : Nat) (k : Nat → Nat) (pos : 0 < P.numStates) (le : P.numStates ≤ m)
    (fixk : ∀ a, a < P.numStates → k a = a) (halt : m ≤ k (H.state H.haltTime)) :
    OTMKleeneT M (modifyP P m k) i {H with state := k ∘ H.state} := by
  have f := fun t h => fixk _ (p.2.2.2.1 t h)
  refine ⟨by simp [p.1,fixk _ pos],p.2.1,p.2.2.1,?_,halt,?_,?_⟩
  · intro t h
    exact show k (H.state t) < m from (f t h).symm ▸ (lt_of_lt_of_le (p.2.2.2.1 t h) le)
  · intro t h
    obtain ⟨s,d,w,r⟩ := p.2.2.2.2.2.1 t h
    simp only [Function.comp_apply,modifyP,f t h,if_pos (p.2.2.2.1 t h),s]
    exact ⟨trivial,d,w,r⟩
  · intro t l h
    obtain ⟨s,d,r⟩ := p.2.2.2.2.2.2 t l h
    have work : H.state t < P.numStates := by
      by_contra! a
      obtain ⟨b,hb,v⟩ := s.1 (P.numStates - 1) (show P.numStates - 1 < H.state t by omega)
      have va : P.numStates - 1 < H.state b := v b (.inr rfl) hb
      have := p.2.2.2.1 b (chain hb h)
      omega
    refine ⟨?_,d,r⟩
    change IsLimInf M Nat.lt t (k ∘ H.state) (k (H.state t))
    rw [fixk _ work]
    constructor
    · intro u hu
      obtain ⟨a,ha,v⟩ := s.1 u hu
      exact ⟨a,ha,fun b hb bt => by simp only [Function.comp_apply,f _ (chain bt h)]; exact v b hb bt⟩
    · intro a ha
      obtain ⟨b,hb,bt,v⟩ := s.2 a ha
      exact ⟨b,hb,bt,by simp only [Function.comp_apply,f _ (chain bt h)]; exact v⟩

lemma noSink (P : OTMProgram) (k : Nat → Nat) {i K}
    (q : OTMKleeneT M (modifyP P (P.numStates+1) k) i K)
    (a) (ha : M.le a K.haltTime) (s : K.state a = P.numStates) : False := by
  have bound : ∀ t, M.le a t → M.le t K.haltTime → K.state t = P.numStates := by
    intro t
    induction t using M.wf.induction with
    | h t ih =>
      intro at' th
      rcases at' with at'|rfl
      · by_cases u : ∃ b, t = M.succ b
        · obtain ⟨b,rfl⟩ := u
          have ab : M.le a b := by
            rcases M.lt_trichotomy a b with h|h|h
            · exact .inl h
            · exact .inr h
            · exact (M.lt_irrefl _ (chain at' (Or.symm (M.succ_le_of_lt h)))).elim
          have bh := chain (M.lt_succ b) th
          have eq := (q.2.2.2.2.2.1 b bh).1
          have bnd := ih b (M.lt_succ b) ab (.inl bh)
          simp [modifyP,bnd] at eq
          exact eq
        have l : M.IsLimit t := by
          refine ⟨?_,fun b h => u ⟨b,h⟩⟩
          intro h
          rw [h] at at'
          exact M.lt_irrefl _ (chain at' ((M.zero_le a).symm.imp_right Eq.symm))
        have lim := (q.2.2.2.2.2.2 t l th).1
        apply Nat.le_antisymm
        · by_contra! h
          obtain ⟨b,hb,v⟩ := lim.1 P.numStates h
          rcases M.lt_trichotomy a b with ab|ab|ab
          · exact Nat.lt_irrefl _ ((ih b hb (.inl ab) (.inl (chain hb th))) ▸
              (v b (.inr rfl) hb) : P.numStates < P.numStates)
          · subst b; exact (Nat.lt_irrefl _ (by simpa only [s] using! v a (.inr rfl) at'))
          · exact (Nat.lt_irrefl _ (by simpa only [s] using! v a (.inl ab) at'))
        · obtain ⟨b,ab,bt,v⟩ := lim.2 a at'
          rw [ih b bt ab (.inl (chain bt th))] at v
          exact v.elim Nat.le_of_lt Nat.le_of_eq
      · exact s
  have g : P.numStates + 1 ≤ K.state K.haltTime := q.2.2.2.2.1
  rw [bound _ ha (.inr rfl)] at g
  omega

lemma positiveP {S} (d : OTMDecidable M S) :
    ∃ P, OTMDecides M P S ∧ 0 < P.numStates := by
  obtain ⟨P,p⟩ := d
  by_cases h : 0 < P.numStates
  · exact ⟨P,p,h⟩
  have z : P.numStates = 0 := by omega
  refine ⟨⟨1,fun _ b => ⟨b,.stay,1⟩⟩,?_,by decide⟩
  intro i
  obtain ⟨H,q,a⟩ := p i
  have eq := (M.zero_le H.haltTime).resolve_right (fun t => h
    (lt_of_le_of_lt (Nat.zero_le _) (q.2.2.2.1 _ t)))
  have si := a.mp (by rw [eq,q.1,z])
  classical
  let f := fun t => if t = M.zero then 0 else 1
  have fs : f (M.succ M.zero) = 1 := by
    apply if_neg
    intro e
    have u := M.lt_succ M.zero
    rw [e] at u
    exact M.lt_irrefl _ u
  have small : ∀ t, M.lt t (M.succ M.zero) → t = M.zero := by
    intro t ht
    exact (M.zero_le t).resolve_right (fun u =>
      M.lt_irrefl _ (chain ht (Or.symm (M.succ_le_of_lt u))))
  refine ⟨⟨M.succ M.zero,f,fun _ => M.zero,fun _ => H.tape M.zero⟩,?_,iff_of_true fs si⟩
  refine ⟨if_pos rfl,rfl,q.2.2.1,?_,Nat.le_of_eq fs.symm,?_,?_⟩
  · intro t ht
    simp [small t ht,f]
  · intro t ht
    rw [small t ht]
    exact ⟨fs,rfl,rfl,fun _ _ => rfl⟩
  · intro t l ht
    exact (ht.elim (fun u => l.1 (small t u)) (l.2 _)).elim

lemma complementP {S} (d : OTMDecidable M S) :
    OTMDecidable M (fun i => ¬ S i) := by
  obtain ⟨P,p,pos⟩ := positiveP d
  let k := fun a => if a < P.numStates then a else
    if a = P.numStates then P.numStates+1 else P.numStates
  refine ⟨modifyP P P.numStates k,fun i => ?_⟩
  obtain ⟨H,q,a⟩ := p i
  have h := q.2.2.2.2.1
  refine ⟨_,mapped q _ k pos le_rfl (fun _ t => if_pos t) ?_,?_⟩
  · dsimp [k]; split_ifs <;> omega
  · change k (H.state H.haltTime) = P.numStates ↔ ¬ S i
    rw [← a]
    dsimp [k]; split_ifs <;> omega

lemma semiP {S} (d : OTMDecidable M S) : OTMSemiDecidable M S := by
  obtain ⟨P,p,pos⟩ := positiveP d
  let k := fun a => if a < P.numStates then a else
    if a = P.numStates then P.numStates+1 else P.numStates
  have fixk : ∀ a, a < P.numStates → k a = a := fun _ h => if_pos h
  refine ⟨modifyP P (P.numStates+1) k,fun i => ?_⟩
  obtain ⟨H,q,a⟩ := p i
  constructor
  · intro si
    exact ⟨_,mapped q _ k pos (Nat.le_succ _) fixk (by simp [a.mpr si,k])⟩
  rintro ⟨K,r⟩
  have cmp := compareRuns (ident M) q r k fixk (fixk _ pos)
    (fun _ _ h => if_pos h)
  apply a.mp
  by_cases h : M.le H.haltTime K.haltTime
  · have eq : k (H.state H.haltTime) = K.state H.haltTime := (cmp _ (.inr rfl) h).1
    by_contra ne
    apply noSink P k r _ h
    rw [← eq]
    simp [k,ne,Nat.not_lt_of_ge q.2.2.2.2.1]
  · have t := (M.lt_trichotomy H.haltTime K.haltTime).resolve_left (fun u => h (.inl u))
    have lt := t.resolve_left (fun u => h (.inr u))
    have eq : k (H.state K.haltTime) = K.state K.haltTime := (cmp _ (.inl lt) (.inr rfl)).1
    have w := q.2.2.2.1 _ lt
    rw [fixk _ w] at eq
    have g : P.numStates+1 ≤ K.state K.haltTime := r.2.2.2.2.1
    omega

lemma quant (M : OrdinalModel) (b : Bool) (n : Nat) (R : (Fin n → M.Ord) → Prop) :
    (EvalQ M b n R ↔ EvalQ M (!b) (n + 1) (fun v => R (finTail v))) ∧
    (EvalQ M (!b) n (fun v => ¬ R v) → ¬ EvalQ M b n R) := by
  constructor
  · cases b
    · exact ⟨fun h => ⟨M.zero,h⟩,fun ⟨_,h⟩ => h⟩
    · exact ⟨fun h _ => h,fun h => h M.zero⟩
  induction n generalizing b with
  | zero => cases b <;> exact fun h => h
  | succ n ih =>
    cases b
    · rintro ⟨x,h⟩ g
      exact ih true (fun v => R (finCons x v)) h (g x)
    · rintro h ⟨x,g⟩
      exact ih false (fun v => R (finCons x v)) (h x) g

def rel (a b : Nat × Nat) := a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 < b.2

def model : OrdinalModel where
  Ord := Nat × Nat
  lt := rel
  zero := (0,0)
  succ := fun a => (a.1,a.2+1)
  lt_irrefl := by unfold rel; intros; omega
  lt_trans := by unfold rel; intros; omega
  lt_trichotomy := by intro a b; simp only [rel,Prod.ext_iff]; omega
  wf := by
    constructor
    rintro ⟨a,b⟩
    induction a using Nat.strong_induction_on generalizing b with
    | h a ih =>
      induction b using Nat.strong_induction_on with
      | h b j =>
        constructor
        rintro ⟨c,d⟩ h
        change c < a ∨ c = a ∧ d < b at h
        rcases h with h|⟨rfl,h⟩
        · exact ih c h d
        · exact j d h
  zero_le := by intro a; simp only [rel,Prod.ext_iff]; omega
  lt_succ := by intro a; exact .inr ⟨rfl,Nat.lt_succ_self _⟩
  succ_le_of_lt := by intro a b; simp only [rel,Prod.ext_iff]; omega

lemma constantLim {X : Type} {r : X → X → Prop} {l : M.Ord} {f : M.Ord → X}
    (h : M.IsLimit l) (c : ∀ t, M.lt t l → f t = f l) :
    IsLimInf M r l f (f l) :=
  ⟨fun _ u => ⟨M.zero,(M.zero_le l).resolve_left h.1,fun t _ a => by rw [c t a]; exact u⟩,
   fun t a => ⟨t,.inr rfl,a,.inr (c t a)⟩⟩

lemma witness {l : M.Ord} (lim : M.IsLimit l) :
    ∃ (P : OTMProgram) (H : OTMTranscript M),
      OTMKleeneT M P l H ∧ M.lt l H.haltTime ∧ H.head H.haltTime = l := by
  classical
  let P : OTMProgram := ⟨1,fun _ b => if b then ⟨true,.stay,1⟩ else ⟨false,.right,0⟩⟩
  let H : OTMTranscript M := ⟨M.succ l,fun t => if t = M.succ l then 1 else 0,
    fun t => if t = M.succ l then l else t,fun _ x => decide (x = l)⟩
  have before : ∀ t, M.lt t (M.succ l) → H.state t = 0 ∧ H.head t = t := by
    intro t ht
    have ne : t ≠ M.succ l := by
      intro e; subst t; exact M.lt_irrefl _ ht
    simp [H,ne]
  have z := before _ (M.lt_trans ((M.zero_le l).resolve_left lim.1) (M.lt_succ l))
  refine ⟨P,H,?_,M.lt_succ l,by simp [H]⟩
  refine ⟨z.1,z.2,by simp [H],fun t ht => by rw [(before t ht).1]; exact Nat.zero_lt_one,
    by simp [P,H],?_,?_⟩
  · intro t ht
    obtain ⟨s,d⟩ := before t ht
    dsimp only
    rw [s,d]
    by_cases e : t = l
    · subst t
      simp [H,P,MoveHead]
    · have ne : M.succ t ≠ M.succ l := fun u => e (predUnique u)
      simp [H,P,e,ne,MoveHead]
  · intro a ha ah
    have lt := ah.resolve_right (ha.2 l)
    obtain ⟨s,d⟩ := before a lt
    refine ⟨constantLim ha (fun t h => (before t (M.lt_trans h lt)).1.trans s.symm),
      ?_,fun _ => constantLim ha (fun _ _ => rfl)⟩
    rw [d]
    constructor
    · intro u hu
      refine ⟨M.succ u,(M.succ_le_of_lt hu).resolve_left (Ne.symm (ha.2 u)),?_⟩
      intro t ut ta
      rw [(before t (M.lt_trans ta lt)).2]
      exact chain (M.lt_succ u) ut
    · intro t ta
      exact ⟨t,.inr rfl,ta,.inl (by rw [(before t (M.lt_trans ta lt)).2]; exact ta)⟩

end OMA.Aux_mo_221628

open OMA.S_mo_221628 OMA.Aux_mo_221628

theorem OMA.solution : type_of% @OMA.S_mo_221628.main := by
  refine ⟨?_,?_,?_,?_⟩
  · intro M P i H K p q
    exact uniqueRun (ident M) p q
  · intro M N e P i H K p q
    obtain ⟨eq,u⟩ := uniqueRun e p q
    obtain ⟨s,d,_⟩ := u _ (.inr rfl)
    rw [eq] at s d
    exact ⟨eq,s,d⟩
  · intro M
    refine ⟨?_,?_,quant M⟩
    · intro S d
      have c := complementP d
      obtain ⟨Q,h⟩ := semiP c
      exact ⟨c,semiP d,Q,fun i => by rw [← h]; exact not_not.symm⟩
    · intro enum surj d
      obtain ⟨Q,h⟩ := semiP (complementP d)
      obtain ⟨i,hi⟩ := surj Q
      have a := h i
      dsimp only [HaltsOnSelf] at a
      rw [hi] at a
      exact iff_not_self a.symm
  · have l : model.IsLimit (1,0) := by
      constructor
      · exact fun h => Nat.one_ne_zero (congrArg Prod.fst h)
      · intro a h
        exact Nat.succ_ne_zero a.2 (congrArg Prod.snd h.symm)
    obtain ⟨P,H,q⟩ := witness l
    exact ⟨model,(1,0),P,H,l,q⟩
