import OMAStatements.S_mo_331068
import Mathlib

-- Problem: mo-331068
-- Upstream: https://mathoverflow.net/questions/331068
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_331068
namespace OMA.Aux_mo_331068
variable {L : Lang} {M : Struct L} {A S : M.Dom → Prop} {n : ℕ}

lemma ec {α β : Type} (f : α → β) (x : α) (a : Fin n → α) :
    (fun i => f (envCons x a i)) = envCons (f x) (fun i => f (a i)) := by
  funext i
  cases i using Fin.cases <;> rfl

lemma tv : ElemSub M S ↔ TVTest M S := by
  constructor
  · rintro ⟨hc,h⟩
    refine ⟨hc, ?_⟩
    intro k p a ha he
    let b : Fin k → Subtype S := fun i => ⟨a i, ha i⟩
    obtain ⟨x,hx⟩ := (h (.ex p) b).mpr he
    exact ⟨x.val,x.property,by
      have hh := (h p (envCons x b)).mp hx
      exact (congrArg (Sat M p) (ec (fun z : Subtype S => z.val) x b)).mp hh
      ⟩
  · rintro ⟨hc,h⟩
    refine ⟨hc, ?_⟩
    intro k p
    have et {m} (a : Fin m → Subtype S) (t : Term L m) :
        (evalTerm (subStruct M S hc) a t).val = evalTerm M (fun i => (a i).val) t := by
      cases t <;> rfl
    induction p with
    | eq t u => intro a
                exact (@Subtype.ext_iff M.Dom S (evalTerm (subStruct M S hc) a t) (evalTerm (subStruct M S hc) a u)).trans (iff_of_eq (congrArg₂ Eq (et a t) (et a u)))
    | rel r ts => intro a
                  exact iff_of_eq (congrArg (M.relInterp r) (funext fun i => et a (ts i)))
    | not _ ih => intro a; exact not_congr (ih a)
    | and _ _ i j => intro a; exact and_congr (i a) (j a)
    | ex p ih =>
      intro a
      have henv (x : Subtype S) := ec (fun z : Subtype S => z.val) x a
      constructor
      · rintro ⟨x,hx⟩; exact ⟨x.val,(congrArg (Sat M p) (henv x)).mp ((ih _).mp hx)⟩
      · intro he
        obtain ⟨x,hx,hp⟩ := h p _ (fun i => (a i).property) he
        exact ⟨⟨x,hx⟩,(ih _).mpr ((congrArg (Sat M p) (henv ⟨x,hx⟩)).mpr hp)⟩

lemma auto (s : Aut M) (p : Formula L n) (a : Fin n → M.Dom) :
    Sat M p (fun i => s.toFun (a i)) ↔ Sat M p a := by
  have et {m} (b : Fin m → M.Dom) (t : Term L m) :
      evalTerm M (fun i => s.toFun (b i)) t = s.toFun (evalTerm M b t) := by
    cases t with
    | var => rfl
    | const c => exact (s.map_const c).symm
  induction p with
  | eq => simp only [Sat,et,(Function.LeftInverse.injective s.left_inv).eq_iff]
  | rel => simp only [Sat,et,s.map_rel]
  | not _ ih => exact not_congr (ih a)
  | and _ _ i j => exact and_congr (i a) (j a)
  | ex p ih =>
    simp only [Sat]
    constructor
    · rintro ⟨x,hx⟩
      refine ⟨s.invFun x,(ih _).mp ?_⟩
      rwa [ec,s.right_inv]
    · rintro ⟨x,hx⟩
      exact ⟨s.toFun x,by simpa only [ec] using (ih _).mpr hx⟩

lemma fixed (s : Aut M) (hs : ∀ a, A a → s.toFun a = a)
    (b) (hb : InDcl M A b) : s.toFun b = b := by
  obtain ⟨k,p,a,ha,h,u⟩ := hb
  apply u
  simpa only [ec, funext (fun i => hs _ (ha i))] using (auto s p _).mpr h

variable {X : Type}
def Rep (M : Struct L) (v : Fin n → X → M.Dom) (f : X → M.Dom) :=
  ∃ t : Term L n, ∀ x, evalTerm M (fun i => v i x) t = f x

def D (M : Struct L) (A : M.Dom → Prop) (v : Fin n → X → M.Dom) (P : X → Prop) :=
  ∃ B : Set M.Dom, B.Finite ∧ (∀ b ∈ B, A b) ∧
    ∀ {m} (w : Fin m → X → M.Dom), (∀ i, Rep M w (v i)) →
      (∀ b ∈ B, Rep M w (fun _ => b)) →
      ∃ p : Formula L m, ∀ x, Sat M p (fun i => w i x) ↔ P x

variable {v : Fin n → X → M.Dom} {P Q : X → Prop}

lemma negD (h : D M A v P) : D M A v (fun x => ¬ P x) := by
  obtain ⟨B,hf,ha,h⟩ := h
  refine ⟨B,hf,ha,?_⟩
  intro m w hw hb
  obtain ⟨p,hp⟩ := h w hw hb
  exact ⟨.not p,fun x => not_congr (hp x)⟩

lemma andD (h : D M A v P) (g : D M A v Q) : D M A v (fun x => P x ∧ Q x) := by
  obtain ⟨B,hf,ha,h⟩ := h
  obtain ⟨C,cf,ca,g⟩ := g
  refine ⟨B ∪ C,hf.union cf,fun b hb => hb.elim (ha b) (ca b),?_⟩
  intro m w hw hb
  obtain ⟨p,hp⟩ := h w hw (fun b bh => hb b (.inl bh))
  obtain ⟨q,hq⟩ := g w hw (fun b bh => hb b (.inr bh))
  exact ⟨.and p q,fun x => and_congr (hp x) (hq x)⟩

def up (v : Fin n → X → M.Dom) : Fin (n+1) → M.Dom × X → M.Dom :=
  envCons Prod.fst (fun i x => v i x.2)

lemma exD {R : M.Dom × X → Prop} (h : D M A (up (M := M) v) R) :
    D M A v (fun x => ∃ y, R (y,x)) := by
  obtain ⟨B,hf,ha,h⟩ := h
  refine ⟨B,hf,ha,?_⟩
  intro m w hw hb
  have liftR {f} (hr : Rep M w f) : Rep M (up (M := M) w) (fun x => f x.2) := by
    obtain ⟨t,ht⟩ := hr
    cases t with
    | var i => exact ⟨.var i.succ,fun x => ht x.2⟩
    | const c => exact ⟨.const c,fun x => ht x.2⟩
  obtain ⟨p,hp⟩ := h (up (M := M) w) (by
    intro i
    cases i using Fin.cases with
    | zero => exact ⟨.var 0,fun _ => rfl⟩
    | succ i => exact liftR (hw i)) (fun b bh => liftR (hb b bh))
  refine ⟨.ex p,fun x => exists_congr fun y => ?_⟩
  have e : (fun i => up (M := M) w i (y,x)) = envCons y (fun i => w i x) := by
    funext i; cases i using Fin.cases <;> rfl
  rw [← e]
  exact hp _

def Good (M : Struct L) (A : M.Dom → Prop) (v : Fin n → X → M.Dom) (f : X → M.Dom) :=
  (∃ i, v i = f) ∨ (∃ b, A b ∧ (fun _ => b) = f) ∨
    ∃ c, (fun _ => M.constInterp c) = f

lemma liftG {f} (h : Good M A v f) : Good M A (up (M := M) v) (fun x => f x.2) := by
  rcases h with ⟨i,rfl⟩ | ⟨b,hb,rfl⟩ | ⟨c,rfl⟩
  · exact .inl ⟨i.succ,rfl⟩
  · exact .inr (.inl ⟨b,hb,rfl⟩)
  · exact .inr (.inr ⟨c,rfl⟩)

lemma atomic {k} (f : Fin k → X → M.Dom) (hf : ∀ i, Good M A v (f i))
    (h : ∀ {m} (w : Fin m → X → M.Dom), (∀ i, Rep M w (f i)) →
      ∃ p : Formula L m, ∀ x, Sat M p (fun i => w i x) ↔ P x) : D M A v P := by
  classical
  let B (i : Fin k) := if h : ∃ b, A b ∧ (fun _ => b) = f i then
    ({h.choose} : Set M.Dom) else ∅
  have bf (i) : (B i).Finite := by
    unfold B; split <;> simp
  refine ⟨⋃ i, B i, Set.finite_iUnion bf, ?_, ?_⟩
  · intro b hb
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hb
    unfold B at hi
    split at hi
    · rename_i h
      rw [Set.mem_singleton_iff.mp hi]
      exact h.choose_spec.1
    · exact False.elim hi
  intro m w hw hb
  apply h
  intro i
  rcases hf i with ⟨j,hj⟩ | ⟨b,ab,eb⟩ | ⟨c,hc⟩
  · rw [← hj]; exact hw j
  · have hh : ∃ b, A b ∧ (fun _ => b) = f i := ⟨b,ab,eb⟩
    rw [← hh.choose_spec.2]
    exact hb _ (Set.mem_iUnion.mpr ⟨i,by simp [B,hh]⟩)
  · rw [← hc]; exact ⟨.const c,fun _ => rfl⟩

lemma eqD {f g} (hf : Good M A v f) (hg : Good M A v g) :
    D M A v (fun x => f x = g x) := by
  apply atomic ![f,g] (by intro i; fin_cases i; exact hf; exact hg)
  intro m w hw
  obtain ⟨t,ht⟩ := hw 0
  obtain ⟨u,hu⟩ := hw 1
  exact ⟨.eq t u,fun x => by rw [Sat,ht,hu]; rfl⟩

lemma form {K : Lang} (N : Struct K) (e : N.Dom ≃ M.Dom)
    (hc : ∀ c, Good M A v (fun _ => e (N.constInterp c)))
    (r : ∀ {k}, K.Rel k → L.Rel k)
    (hr : ∀ {k} (s : K.Rel k) a, M.relInterp (r s) (fun i => e (a i)) ↔ N.relInterp s a)
    {k} (p : Formula K k) (a : Fin k → X → N.Dom)
    (ha : ∀ i, Good M A v (fun x => e (a i x))) :
    D M A v (fun x => Sat N p (fun i => a i x)) := by
  have term {Y : Type} {m l} (u : Fin m → Y → M.Dom) (b : Fin l → Y → N.Dom)
      (bc : ∀ c, Good M A u (fun _ => e (N.constInterp c)))
      (bh : ∀ i, Good M A u (fun x => e (b i x))) (t : Term K l) :
      Good M A u (fun x => e (evalTerm N (fun i => b i x) t)) := by
    cases t with
    | var i => exact bh i
    | const c => exact bc c
  induction p generalizing X n with
  | eq t u =>
    simp only [Sat]
    simpa only [e.injective.eq_iff] using eqD (term v a hc ha t) (term v a hc ha u)
  | rel s ts =>
    apply atomic _ (fun i => term v a hc ha (ts i))
    intro m w hw
    unfold Rep at hw
    choose t ht using hw
    refine ⟨.rel (r s) t,fun x => ?_⟩
    simp only [Sat,ht,hr]
  | not _ ih => exact negD (ih hc a ha)
  | and _ _ i j => exact andD (i hc a ha) (j hc a ha)
  | ex p ih =>
    let b := envCons (fun z : M.Dom × X => e.symm z.1) (fun i z => a i z.2)
    have h := exD (v := v) (ih (fun c => liftG (hc c)) b (by
      intro i
      cases i using Fin.cases with
      | zero => exact .inl ⟨0,funext fun z => (e.apply_symm_apply z.1).symm⟩
      | succ i => exact liftG (ha i)))
    convert h using 1
    funext x
    apply propext
    rw [Sat]
    rw [← e.exists_congr_right]
    apply exists_congr
    intro y
    have he : (fun i => b i (e y,x)) = envCons y (fun i => a i x) := by
      funext i
      cases i using Fin.cases with
      | zero => exact e.symm_apply_apply y
      | succ => rfl
    rw [he]

lemma satD {k} (p : Formula L k) (a : Fin k → X → M.Dom)
    (ha : ∀ i, Good M A v (a i)) : D M A v (fun x => Sat M p (fun i => a i x)) :=
  form M (Equiv.refl _) (fun c => .inr (.inr ⟨c,rfl⟩)) (fun s => s)
    (fun _ _ => Iff.rfl) p a ha

def U (M : Struct L) (A : M.Dom → Prop) (P : M.Dom → Prop) :=
  D M A (fun _ : Fin 1 => id) P

lemma realize {R} (h : U M A R) :
    ∃ (k : ℕ) (p : Formula L (k+1)) (a : Fin k → M.Dom), (∀ i, A (a i)) ∧
      ∀ x, Sat M p (envCons x a) ↔ R x := by
  obtain ⟨B,hf,ha,h⟩ := h
  let := hf.fintype
  let e := (Fintype.equivFin B).symm
  let a := fun i => (e i).val
  obtain ⟨p,hp⟩ := h (fun i x => envCons x a i) (fun _ => ⟨.var 0,fun _ => rfl⟩) (by
    intro b hb
    obtain ⟨i,hi⟩ := e.surjective ⟨b,hb⟩
    exact ⟨.var i.succ,fun _ => congrArg Subtype.val hi⟩)
  exact ⟨_,p,a,fun i => ha _ (e i).property,hp⟩

lemma unary (p : Formula L (n+1)) (a : Fin n → M.Dom) (ha : ∀ i, A (a i)) :
    U M A (fun x => Sat M p (envCons x a)) := by
  apply satD p (fun i x => envCons x a i)
  intro i
  cases i using Fin.cases with
  | zero => exact .inl ⟨0,rfl⟩
  | succ i => exact .inr (.inl ⟨_,ha i,rfl⟩)

lemma substU {R f} (h : U M A R) (hf : Good M A v f) : D M A v (fun x => R (f x)) := by
  obtain ⟨k,p,a,ha,hp⟩ := realize h
  simp_rw [← hp]
  apply satD p (fun i x => envCons (f x) a i)
  intro i
  cases i using Fin.cases with
  | zero => exact hf
  | succ i => exact .inr (.inl ⟨_,ha i,rfl⟩)

def Cl (M : Struct L) (A : M.Dom → Prop) (d : Bool) (x : M.Dom) :=
  ∃ R, U M A R ∧ R x ∧ (Set.ofPred R).Finite ∧ (d = true → ∀ y, R y → y = x)

lemma acl {x} : Cl M A false x ↔ InAcl M A x := by
  constructor
  · rintro ⟨R,h,hx,hf,_⟩
    obtain ⟨k,p,a,ha,hp⟩ := realize h
    exact ⟨k,p,a,hf.toFinset.toList,ha,(hp _).mpr hx,fun y hy => by
      rw [Finset.mem_toList,Set.Finite.mem_toFinset]; exact (hp _).mp hy⟩
  · rintro ⟨k,p,a,B,ha,hx,hb⟩
    exact ⟨_,unary p a ha,hx,B.finite_toSet.subset (fun y hy => hb y hy),by simp⟩

lemma dcl {x} : Cl M A true x ↔ InDcl M A x := by
  constructor
  · rintro ⟨R,h,hx,_,hu⟩
    obtain ⟨k,p,a,ha,hp⟩ := realize h
    exact ⟨k,p,a,ha,(hp _).mpr hx,fun y hy => hu rfl y ((hp _).mp hy)⟩
  · rintro ⟨k,p,a,ha,hx,hu⟩
    exact ⟨_,unary p a ha,hx,(Set.finite_singleton x).subset (fun y hy => hu y hy),
      fun _ => hu⟩

lemma single {x} (h : Good M A (fun _ : Fin 1 => @id M.Dom) (fun _ => x)) :
    InDcl M A x :=
  dcl.mp ⟨_,eqD (.inl ⟨0,rfl⟩) h,rfl,Set.finite_singleton x,fun _ _ hy => hy⟩

lemma base (x) (h : A x) : InDcl M A x := single (.inr (.inl ⟨x,h,rfl⟩))

lemma incl (x) (h : InDcl M A x) : InAcl M A x := by
  obtain ⟨R,u,hx,hf,_⟩ := dcl.mpr h
  exact acl.mp ⟨R,u,hx,hf,by simp⟩

lemma mono {d x} (h : ∀ a, A a → S a) (hx : Cl M A d x) : Cl M S d x := by
  obtain ⟨R,⟨B,hf,ha,hp⟩,hr,ht,hu⟩ := hx
  exact ⟨R,⟨B,hf,fun b hb => h b (ha b hb),hp⟩,hr,ht,hu⟩

def Small {α : Type} : ℕ → (α → Prop) → Prop
  | 0, R => ¬ ∃ y, R y
  | k+1, R => ¬ ∃ y, R y ∧ ¬ Small k (fun z => R z ∧ z ≠ y)

lemma smallFin {α : Type} (k) {R : α → Prop} (h : Small k R) :
    (Set.ofPred R).Finite := by
  classical
  induction k generalizing R with
  | zero =>
    exact Set.finite_empty.subset fun x hx => False.elim (h ⟨x,hx⟩)
  | succ k ih =>
    by_cases hr : ∃ y, R y
    · obtain ⟨y,hy⟩ := hr
      have hh : Small k (fun z => R z ∧ z ≠ y) := by
        by_contra hn
        exact h ⟨y,hy,hn⟩
      apply ((ih hh).insert y).subset
      intro z hz
      by_cases e : z = y
      · exact .inl e
      · exact .inr ⟨hz,e⟩
    · exact Set.finite_empty.subset fun x hx => False.elim (hr ⟨x,hx⟩)

lemma finSmall {α : Type} (s : Finset α) {R : α → Prop} (h : ∀ x, R x → x ∈ s) :
    Small s.card R := by
  classical
  generalize he : s.card = k
  induction k generalizing R s with
  | zero =>
    rintro ⟨y,hy⟩
    exact (Finset.card_pos.mpr ⟨y,h y hy⟩).ne' he
  | succ k ih =>
    rintro ⟨y,hy,hn⟩
    exact hn (ih (s.erase y) (fun z hz => Finset.mem_erase.mpr ⟨hz.2,h z hz.1⟩)
      (by rw [Finset.card_erase_of_mem (h y hy),he]; rfl))

lemma smallD (k : ℕ) (R : X → M.Dom → Prop)
    (h : ∀ {Y : Type} {m} (w : Fin m → Y → M.Dom) (g : Y → X),
      (∀ i, Good M A w (fun z => v i (g z))) →
      ∀ f, Good M A w f → D M A w (fun z => R (g z) (f z))) :
    D M A v (fun z => Small k (R z)) := by
  induction k generalizing X n <;> 
    have hr := h (up (M := M) v) Prod.snd
      (fun i => .inl ⟨i.succ,rfl⟩) Prod.fst (.inl ⟨0,rfl⟩)
  case zero => exact negD (exD hr)
  case succ k ih =>
    have hh : D M A (up (M := M) v)
        (fun z => Small k (fun y => R z.2 y ∧ y ≠ z.1)) := by
      apply ih (v := up (M := M) v) (fun z y => R z.2 y ∧ y ≠ z.1)
      intro Y m w g hg f hf
      exact andD (h w (fun z => (g z).2) (fun i => hg i.succ) f hf)
        (negD (eqD hf (hg 0)))
    exact negD (exD (andD hr (negD hh)))

lemma remove {d b x} (hb : Cl M A d b) (hx : Cl M (fun z => z = b ∨ A z) d x) :
    Cl M A d x := by
  classical
  obtain ⟨B,hB,bb,bf,bu⟩ := hb
  obtain ⟨R,hR,rx,rf,ru⟩ := hx
  obtain ⟨k,p,a,ha,hp⟩ := realize hR
  let F (t y : M.Dom) := Sat M p (envCons y (fun i => if a i = b then t else a i))
  have fe : F b = R := by
    funext y
    have e : (fun i => if a i = b then b else a i) = a := by
      funext i; split <;> first | rfl | exact Eq.symm (by assumption)
    unfold F
    rw [e]; exact propext (hp y)
  have fd {Y : Type} {m} {w : Fin m → Y → M.Dom} {t y}
      (ht : Good M A w t) (hy : Good M A w y) : D M A w (fun z => F (t z) (y z)) := by
    apply satD p (fun i z => envCons (y z) (fun j => if a j = b then t z else a j) i)
    intro i
    cases i using Fin.cases with
    | zero => exact hy
    | succ i =>
      change Good M A w (fun z => if a i = b then t z else a i)
      split_ifs with h
      · exact ht
      · exact .inr (.inl ⟨_,(ha i).resolve_left h,rfl⟩)
  let l := rf.toFinset.card
  let C (t : M.Dom) := B t ∧ Small l (F t)
  have cb : C b := by
    refine ⟨bb,?_⟩
    rw [fe]
    exact finSmall _ (fun y hy => rf.mem_toFinset.mpr hy)
  have cf : (Set.ofPred C).Finite := bf.subset fun _ ht => ht.1
  let w := up (M := M) (fun _ : Fin 1 => @id M.Dom)
  have ht : Good M A w Prod.fst := .inl ⟨0,rfl⟩
  have cd : D M A w (fun z => C z.1) :=
    andD (substU hB ht) (smallD (v := w) l (fun z => F z.1)
      (fun _ _ hg _ hy => fd (hg 0) hy))
  refine ⟨fun y => ∃ t, C t ∧ F t y, exD (andD cd (fd ht (.inl ⟨Fin.succ 0,rfl⟩))),
    ⟨b,cb,by rwa [fe]⟩, ?_, ?_⟩
  · apply (cf.biUnion (fun t h => smallFin l (R := F t) h.2)).subset
    rintro y ⟨t,hc,hy⟩
    exact Set.mem_biUnion hc hy
  · rintro hd y ⟨t,hc,hy⟩
    rw [bu hd t hc.1,fe] at hy
    exact ru hd y hy

lemma transCl {d x} (hx : Cl M (Cl M A d) d x) : Cl M A d x := by
  classical
  obtain ⟨R,⟨B,hf,ha,hp⟩,hr,ht,hu⟩ := hx
  have aux (T : Set M.Dom) (fin : T.Finite) (sub : ∀ t ∈ T, Cl M A d t)
      (h : Cl M (fun z => z ∈ T ∨ A z) d x) : Cl M A d x := by
    induction T, fin using Set.Finite.induction_on with
    | empty => exact mono (fun _ hz => hz.resolve_left (by simp)) h
    | @insert b s _ _ ih =>
      apply ih (fun t ht => sub t (.inr ht))
      apply remove (b := b) (mono (fun _ hz => Or.inr hz) (sub b (.inl rfl)))
      exact mono (by intro z hz; simp only [Set.mem_insert_iff] at hz; tauto) h
  exact aux B hf ha ⟨R,⟨B,hf,fun _ hb => Or.inl hb,hp⟩,hr,ht,hu⟩

lemma acmono (h : ∀ z, A z → S z) (x) (hx : InAcl M A x) : InAcl M S x :=
  acl.mp (mono h (acl.mpr hx))

lemma acbase (x) (h : A x) : InAcl M A x := incl _ (base _ h)

lemma acac (x) : InAcl M (InAcl M A) x ↔ InAcl M A x :=
  ⟨fun h => acl.mp (transCl (mono (fun _ hz => acl.mpr hz) (acl.mpr h))),acbase x⟩

lemma dcdc (x) : InDcl M (InDcl M A) x ↔ InDcl M A x :=
  ⟨fun h => dcl.mp (transCl (mono (fun _ hz => dcl.mpr hz) (dcl.mpr h))),base x⟩

lemma closed (h : ElemSub M S) (x) : InAcl M S x ↔ S x := by
  refine ⟨fun hx => ?_,acbase _⟩
  obtain ⟨R,hr,rx,rf,_⟩ := acl.mpr hx
  by_contra hn
  have aux (T : Set M.Dom) (fin : T.Finite) (sub : ∀ t ∈ T, S t) :
      U M S (fun y => R y ∧ y ∉ T) := by
    induction T, fin using Set.Finite.induction_on with
    | empty => simpa using hr
    | @insert b s _ _ ih =>
      have hh := andD (ih (fun t ht => sub t (.inr ht)))
        (negD (eqD (.inl ⟨0,rfl⟩) (.inr (.inl ⟨b,sub b (.inl rfl),rfl⟩))))
      unfold U
      convert hh using 1
      funext y
      apply propext
      simp only [Set.mem_insert_iff,id_eq]
      tauto
  obtain ⟨k,p,a,ha,hp⟩ := realize (aux {t | R t ∧ S t} (rf.subset (fun _ ht => ht.1))
    (fun _ ht => ht.2))
  obtain ⟨y,sy,hy⟩ := (tv.mp h).2 p a ha ⟨x,(hp _).mpr ⟨rx,fun ht => hn ht.2⟩⟩
  exact ((hp _).mp hy).2 ⟨((hp _).mp hy).1,sy⟩

lemma strong (h : IsStronglyMinimal M) (hi : IsInfinite (InAcl M (fun _ => False))) :
    HasAlgSkolem M := by
  intro T
  apply tv.mpr
  refine ⟨fun c => incl _ (single (.inr (.inr ⟨c,rfl⟩))),?_⟩
  intro k p a ha he
  rcases h.2 p a with ⟨B,hb⟩ | ⟨B,hb⟩
  · obtain ⟨x,hx⟩ := he
    exact ⟨x,(acac _).mp ⟨k,p,a,B,ha,hx,hb⟩,hx⟩
  · obtain ⟨x,hx,hn⟩ := hi B
    exact ⟨x,acmono (fun _ hf => hf.elim) _ hx,by by_contra he'; exact hn (hb x he')⟩

lemma infRange {α : Type} (f : ℕ → α) (hf : Function.Injective f) {P : α → Prop}
    (h : ∀ i, P (f i)) : IsInfinite P := by
  classical
  intro B
  obtain ⟨x,hx,hb⟩ := (Set.infinite_range_of_injective hf).exists_notMem_finite B.finite_toSet
  obtain ⟨i,rfl⟩ := hx
  exact ⟨_,h i,hb⟩

lemma expand (M : Struct L) (c : ℕ → M.Dom) (h : IsStronglyMinimal M)
    (hc : Function.Injective c) :
    IsStronglyMinimal (expandStruct M c) ∧ HasAlgSkolem (expandStruct M c) := by
  have hs : IsStronglyMinimal (expandStruct M c) := by
    refine ⟨h.1,?_⟩
    intro k p a
    have hu : U M (fun _ => True) (fun x => Sat (expandStruct M c) p (envCons x a)) := by
      apply form (expandStruct M c) (Equiv.refl M.Dom)
        (fun s => .inr (.inl ⟨_,trivial,rfl⟩)) (fun s => s) (fun _ _ => Iff.rfl)
        p (fun i x => envCons x a i)
      intro i
      cases i using Fin.cases with
      | zero => exact .inl ⟨0,rfl⟩
      | succ i => exact .inr (.inl ⟨a i,trivial,rfl⟩)
    obtain ⟨m,q,b,_,hq⟩ := realize hu
    have hh := h.2 q b
    simp only [hq] at hh
    exact hh
  exact ⟨hs,strong hs (infRange c hc (fun i =>
    incl _ (single (.inr (.inr ⟨Sum.inr i,rfl⟩)))) )⟩

def emptyLang : Lang := ⟨fun _ => Empty,Empty⟩
def eqModel (α : Type) : Struct emptyLang :=
  ⟨α,fun r => Empty.elim r,fun c => Empty.elim c⟩

def perm {α : Type} (e : Equiv.Perm α) : Aut (eqModel α) :=
  ⟨e,e.symm,e.left_inv,e.right_inv,fun c => Empty.elim c,fun r => Empty.elim r⟩

lemma moveNat (p : Formula emptyLang (n+1)) (a : Fin n → ℕ) (x y : ℕ)
    (hx : ∀ i, a i ≠ x) (hy : ∀ i, a i ≠ y)
    (h : Sat (eqModel ℕ) p (envCons x a)) : Sat (eqModel ℕ) p (envCons y a) := by
  have hh := (auto (perm (Equiv.swap x y)) p _).mpr h
  have e : (fun i => Equiv.swap x y (envCons x a i)) = envCons y a := by
    funext i
    cases i using Fin.cases with
    | zero => exact Equiv.swap_apply_left _ _
    | succ i => exact Equiv.swap_apply_of_ne_of_ne (hx i) (hy i)
  exact (congrArg (Sat (eqModel ℕ) p) e).mp hh

lemma natStrong : IsStronglyMinimal (eqModel ℕ) := by
  refine ⟨infRange (α := ℕ) id Function.injective_id (fun _ => trivial),?_⟩
  intro k p a
  let B := List.ofFn a
  have aux (x) (hx : x ∉ B) : ∀ i, a i ≠ x :=
    fun i hi => hx (List.mem_ofFn.mpr ⟨i,hi⟩)
  by_cases he : ∃ x, x ∉ B ∧ Sat (eqModel ℕ) p (envCons x a)
  · obtain ⟨x,hx,h⟩ := he
    right
    exact ⟨B,fun y hy => by
      by_contra hn
      exact hy (moveNat p a x y (aux x hx) (aux y hn) h)⟩
  · left
    exact ⟨B,fun x hx => by by_contra hn; exact he ⟨x,hn,hx⟩⟩

lemma inhabitedSub (h : ElemSub M S) (x : M.Dom) : ∃ y, S y := by
  obtain ⟨y,hy,_⟩ := (tv.mp h).2 (n := 0) (.eq (.var 0) (.var 0))
    Fin.elim0 (fun i => Fin.elim0 i) ⟨x,rfl⟩
  exact ⟨y,hy⟩

lemma natFail : ¬ HasAlgSkolem (eqModel ℕ) := by
  intro h
  obtain ⟨x,k,p,a,B,ha,hx,hb⟩ := inhabitedSub (h (fun _ => False)) (0 : ℕ)
  obtain ⟨y,_,hy⟩ := natStrong.1 B
  exact hy (hb y (moveNat p a x y (fun i => (ha i).elim) (fun i => (ha i).elim) hx))

lemma boolAlg : HasAlgSkolem (eqModel Bool) := by
  intro T
  have allB (x) : InAcl (eqModel Bool) T x := by
    refine ⟨0,.eq (.var 0) (.var 0),Fin.elim0,[true,false],fun i => Fin.elim0 i,rfl,?_⟩
    intro y _
    change Bool at y
    change y ∈ ([true,false] : List Bool)
    cases y <;> simp
  apply tv.mpr
  refine ⟨fun _ => allB _,?_⟩
  rintro k p a _ ⟨x,hx⟩
  exact ⟨x,allB x,hx⟩

lemma boolFail : ¬ HasSkolem (eqModel Bool) := by
  intro h
  obtain ⟨x,hx⟩ := inhabitedSub (h (fun _ => False)) true
  have he := fixed (perm (Equiv.swap true false)) (A := fun _ => False)
    (fun _ hf => hf.elim) x hx
  change Equiv.swap true false x = x at he
  change Bool at x
  cases x <;> simp at he

end OMA.Aux_mo_331068
open OMA.Aux_mo_331068

theorem OMA.solution : type_of% @OMA.S_mo_331068.main := by
  refine ⟨fun _ _ _ => tv,fun _ _ _ => ⟨base,incl,dcdc,acac⟩,fun _ _ _ => closed,
    fun _ _ _ => fixed,?_,?_,fun _ _ => strong,fun _ M c h hc => expand M c h hc,?_,
    ⟨emptyLang,eqModel Bool,boolAlg,boolFail⟩⟩
  · intro L M h
    have e (A : M.Dom → Prop) (x) : InDcl M A x ↔ InAcl M A x :=
      ⟨incl _,fun hx => (closed (h A) x).mp (acmono base _ hx)⟩
    exact ⟨fun A => (show InDcl M A = InAcl M A from funext fun x => propext (e A x)) ▸ h A,e⟩
  · intro L M
    exact ⟨fun h A => ⟨h A,fun _ hn ha x hx => (closed hn x).mp (acmono ha x hx)⟩,
      fun h A => (h A).1⟩
  · exact ⟨emptyLang,eqModel ℕ,id,natStrong,natFail,
      expand (eqModel ℕ) id natStrong Function.injective_id⟩
