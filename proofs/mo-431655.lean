import OMAStatements.S_mo_431655
import Mathlib

-- Problem: mo-431655
-- Upstream: https://mathoverflow.net/questions/431655
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_431655
namespace OMA.Aux_mo_431655

variable {H : CumHierarchy} {b : H.Idx} {r : Nat → H.Univ}

lemma extIn (h : EnvInStage H b r) {x} (hx : H.stage b x) :
    EnvInStage H b (extendEnv r x) := by
  rintro (_|i)
  exact hx
  exact h i

lemma delta (f : SetForm) (d : IsDelta0 f) (h : EnvInStage H b r) :
    SatStage H b r f ↔ SatFull H r f := by
  induction f generalizing r <;> simp only [IsDelta0] at d <;>
    simp only [SatStage, SatFull]
  case imp a c i j => rw [i d.1 h, j d.2 h]
  case bAll k a i =>
    exact ⟨fun p x m => let s := H.trans_stage b _ _ m (h k);
                         (i d (extIn h s)).mp (p x s m),
      fun p x s m => (i d (extIn h s)).mpr (p x m)⟩
  case bEx k a i =>
    constructor
    · rintro ⟨x,s,m,p⟩
      exact ⟨x,m,(i d (extIn h s)).mp p⟩
    · rintro ⟨x,m,p⟩
      have s := H.trans_stage b _ _ m (h k)
      exact ⟨x,s,m,(i d (extIn h s)).mpr p⟩

lemma zero (H : CumHierarchy) (b : H.Idx) : SigmaElemStage 0 H b := by
  intro f r d h
  apply delta f _ h
  suffices ∀ g, (IsSigma 0 g → IsDelta0 g) ∧ (IsPi 0 g → IsDelta0 g) from
    (this f).1 d
  intro g
  induction g <;> constructor <;> intro p <;> cases p <;> simp_all [IsDelta0]

lemma up {n : Nat} (e : SigmaElemStage n H b) (f : SetForm) :
    (IsSigma (n+1) f → ∀ r, EnvInStage H b r → SatStage H b r f → SatFull H r f) ∧
    (IsPi (n+1) f → ∀ r, EnvInStage H b r → SatFull H r f → SatStage H b r f) := by
  induction f <;> constructor <;> intro d r h p <;> cases d
  all_goals try exact (delta _ (by assumption) h).mp p
  all_goals try exact (delta _ (by assumption) h).mpr p
  all_goals try exact (e _ r (by assumption) h).mpr p
  all_goals
    try
      apply Classical.byContradiction
      intro q
      exact (e (.imp _ .bot) r (.imp (by assumption) (.of_delta0 trivial)) h).mpr q p
  all_goals simp only [SatFull, SatStage] at p ⊢
  all_goals
    first
    | rename_i a c _ _
      exact fun q => c.1 ‹_› r h (p (a.2 ‹_› r h q))
    | rename_i a c _ _
      exact fun q => c.2 ‹_› r h (p (a.1 ‹_› r h q))
    | rename_i k _ i d
      exact fun x m => let s := H.trans_stage b _ _ m (h k);
                       i.1 d _ (extIn h s) (p x s m)
    | rename_i i d
      exact fun x s m => i.2 d _ (extIn h s) (p x m)
    | rename_i i d
      exact fun x s => i.2 d _ (extIn h s) (p x)
    | rename_i i d
      obtain ⟨x,s,m,q⟩ := p
      exact ⟨x,m,i.1 d _ (extIn h s) q⟩
    | rename_i k _ i d
      obtain ⟨x,m,q⟩ := p
      have s := H.trans_stage b _ _ m (h k)
      exact ⟨x,s,m,i.2 d _ (extIn h s) q⟩
    | rename_i i d
      obtain ⟨x,s,q⟩ := p
      exact ⟨x,i.1 d _ (extIn h s) q⟩

lemma bridge (H : CumHierarchy) (b : H.Idx) :
    SigmaElemStage 1 H b ↔
      ∀ f r, IsPi 1 f → EnvInStage H b r → SatStage H b r f → SatFull H r f := by
  constructor
  · intro e f r d h p
    by_contra q
    exact (e (.imp f .bot) r (.imp d (.of_delta0 trivial)) h).mpr q p
  · intro e f r d h
    refine ⟨(up (zero H b) f).1 d r h, fun p => ?_⟩
    by_contra q
    exact e (.imp f .bot) r (.imp d (.of_delta0 trivial)) h q p

def agree (H : CumHierarchy) (k : Nat) (r s : Nat → H.Univ) :=
  ∀ i, i < k → r i = s i

lemma more {k l} {s : Nat → H.Univ} (h : agree H k r s) (a : l ≤ k) :
    agree H l r s := fun i hi => h i (lt_of_lt_of_le hi a)

lemma liftEq {k} {s : Nat → H.Univ} (h : agree H k r s) (x : H.Univ) :
    agree H k (extendEnv r x) (extendEnv s x) := by
  rintro (_|i) hi
  · rfl
  · exact h i (by omega)

lemma finiteVars (H : CumHierarchy) (f : SetForm) :
    ∃ k, ∀ r s, agree H k r s → (SatFull H r f ↔ SatFull H s f) := by
  induction f with
  | eq i j | mem i j =>
    exact ⟨i+j+1, fun r s h => by simp only [SatFull, h i (by omega), h j (by omega)]⟩
  | bot => exact ⟨0,fun _ _ _ => Iff.rfl⟩
  | imp _ _ a c =>
    obtain ⟨k,i⟩ := a
    obtain ⟨l,j⟩ := c
    exact ⟨k+l, fun r s h => by
      simp only [SatFull, i r s (more h (by omega)), j r s (more h (by omega))]⟩
  | bAll j _ a | bEx j _ a =>
    obtain ⟨k,i⟩ := a
    refine ⟨j+k+1, fun r s h => ?_⟩
    simp only [SatFull, h j (by omega), fun x => i _ _ (liftEq (more h (by omega)) x)]
  | all _ a | ex _ a =>
    obtain ⟨k,i⟩ := a
    exact ⟨k,fun r s h => by simp only [SatFull, fun x => i _ _ (liftEq h x)]⟩

lemma positive (n : Nat) (H : CumHierarchy) (ref : SigmaElemPiReflecting n (n+2) H) :
    SigmaCollection (n+1) H ∧ SigmaAdmissible (n+1) H := by
  have coll : SigmaCollection (n+1) H := by
    intro f r a d hr t
    obtain ⟨k,hk⟩ := finiteVars H f
    let s := Function.update r k a
    have sk : s k = a := Function.update_self .. 
    have eqv (x y : H.Univ) := hk _ _ (liftEq (liftEq
      (show agree H k s r from fun i hi => Function.update_of_ne hi.ne _ _) x) y)
    have bs : BoundedEnv H s := by
      obtain ⟨b,h⟩ := hr
      obtain ⟨c,u⟩ := H.covering a
      obtain ⟨w,v⟩ := H.directed b c
      refine ⟨w,fun i => v _ ?_⟩
      by_cases z : i = k
      · rw [z,sk]
        exact .inr u
      · simp only [s, Function.update_of_ne z]
        exact .inl (h i)
    obtain ⟨b,h,e,p⟩ := ref (.bAll k (.ex f)) s (.of_sigma (.bAll (.ex d))) bs (by
      simp only [SatFull,sk,eqv]
      exact t)
    refine ⟨b,fun x m => ?_⟩
    have mx : H.mem x (s k) := sk.symm ▸ m
    have sx := H.trans_stage b _ _ mx (h k)
    obtain ⟨y,sy,q⟩ := p x sx mx
    exact ⟨y,sy,(eqv x y).mp ((up e f).1 d _ (extIn (extIn h sx) sy) q)⟩
  refine ⟨coll,?_⟩
  intro f r a d h t
  obtain ⟨b,p⟩ := coll f r a d h (fun x m => (t x m).imp fun _ q => q.1)
  refine ⟨b,fun x y m q => ?_⟩
  obtain ⟨z,sz,u⟩ := p x m
  obtain ⟨w,_,v⟩ := t x m
  rwa [(v y q).trans (v z u).symm]

lemma bare (H : CumHierarchy) (p : PiReflecting 2 H) :
    SigmaCollection 1 H ∧ SigmaAdmissible 1 H := by
  apply positive 0
  intro f r d h t
  obtain ⟨b,e,q⟩ := p f r d h t
  exact ⟨b,e,zero H b,q⟩

lemma isoSat (H : CumHierarchy) (b : H.Idx) (g : H.Univ → H.Univ)
    (inj : Function.Injective g) (mem : ∀ x y, H.mem (g x) (g y) ↔ H.mem x y)
    (ran : ∀ y, H.stage b y ↔ ∃ x, g x = y) (f : SetForm) (r : Nat → H.Univ) :
    SatStage H b (g ∘ r) f ↔ SatFull H r f := by
  have ext (x : H.Univ) (s : Nat → H.Univ) :
      extendEnv (g ∘ s) (g x) = g ∘ extendEnv s x := by
    funext i
    cases i <;> rfl
  have fa (P : H.Univ → Prop) : (∀ y, H.stage b y → P y) ↔ ∀ x, P (g x) := by
    simp [ran]
  have ex (P : H.Univ → Prop) : (∃ y, H.stage b y ∧ P y) ↔ ∃ x, P (g x) := by
    simp [ran]
  induction f generalizing r <;>
    simp_all only [SatStage,SatFull,Function.comp_apply,inj.eq_iff]

inductive U where
  | root
  | x (i : Nat)
  | y (i : Nat) (j : Option (Nat × Nat))
  | z (i : Nat) (j : Nat × Nat)

open U

def rel : U → U → Prop
  | x _, root => True
  | x i, y k _ => i = k
  | y i j, z k p => i = k ∧ j = some p
  | _, _ => False

def rank : U → Nat
  | x _ => 0
  | root | y _ _ => 1
  | z _ _ => 2

def st (n : Nat) : U → Prop
  | root | x _ => True
  | y i none => i < n
  | y _ (some p) => p.1 ≤ n
  | z i p => p.1 < n ∨ (p.1 = n ∧ (i < n ∨ 0 < p.2))

def M : CumHierarchy where
  Idx := Nat
  Univ := U
  mem := rel
  stage := st
  trans_stage := by
    intro n a c
    cases a <;> cases c <;> simp [rel,st]
    rintro rfl rfl h
    omega
  directed := by
    intro n m
    refine ⟨n+m+1, ?_⟩
    rintro (_|i|⟨i,_|p⟩|⟨i,p⟩) <;> simp [st] <;> omega
  covering := by
    intro a
    cases a with
    | root | x => exact ⟨0,trivial⟩
    | y i j =>
      cases j with
      | none => exact ⟨i+1, Nat.lt_succ_self _⟩
      | some p => exact ⟨p.1, le_rfl⟩
    | z i p => exact ⟨p.1+1, Or.inl (Nat.lt_succ_self _)⟩

def pack (n i : Nat) (p : Nat × Nat) : Nat × Nat :=
  if p.1 < n then p else
    (n, Nat.pair (p.1-n) p.2 + (if i < n then 0 else 1))

lemma packInj (n i : Nat) : Function.Injective (pack n i) := by
  rintro ⟨a,b⟩ ⟨c,d⟩
  simp only [pack, Prod.mk.injEq]
  by_cases ha : a < n <;> by_cases hc : c < n <;>
    simp [ha,hc,Nat.pair_eq_pair] <;> omega

lemma packRange (n i : Nat) (p : Nat × Nat) :
    st n (z i p) ↔ ∃ q, pack n i q = p := by
  constructor
  · intro h
    rcases (show p.1 < n ∨ (p.1 = n ∧ (i < n ∨ 0 < p.2)) from h) with h|⟨h,u⟩
    · exact ⟨p,if_pos h⟩
    let a := if i < n then 0 else 1
    have le : a ≤ p.2 := by unfold a; split <;> omega
    let t := Nat.unpair (p.2-a)
    refine ⟨(n+t.1,t.2), ?_⟩
    apply Prod.ext
    · simp [pack,h]
    · simp [pack,t,Nat.pair_unpair ]
      exact Nat.sub_add_cancel le
  · rintro ⟨q,rfl⟩
    unfold pack
    split
    · exact Or.inl (by assumption)
    · simp [st]
      split <;> omega

def tag (n i : Nat) : Option (Nat × Nat) → Option (Nat × Nat)
  | none => if i < n then none else some (n,0)
  | some p => some (pack n i p)

lemma tagInj (n i : Nat) : Function.Injective (tag n i) := by
  have ne (p) : tag n i none ≠ some (pack n i p) := by
    intro e
    have h := (packRange n i _).mpr ⟨p,rfl⟩
    simp only [tag] at e
    split at e
    · contradiction
    · rw [← Option.some.inj e] at h
      simp [st] at h
      contradiction
  intro a b h
  cases a <;> cases b
  · rfl
  · exact (ne _ h).elim
  · exact (ne _ h.symm).elim
  · exact congrArg some (packInj n i (Option.some.inj h))

lemma tagRange (n i : Nat) (j : Option (Nat × Nat)) :
    st n (y i j) ↔ ∃ q, tag n i q = j := by
  constructor
  · cases j with
    | none => exact fun h => ⟨none,if_pos h⟩
    | some p =>
      intro h
      by_cases a : st n (z i p)
      · obtain ⟨q,rfl⟩ := (packRange n i p).mp a
        exact ⟨some q,rfl⟩
      · simp only [st] at h a
        refine ⟨none,?_⟩
        rw [tag,if_neg (by omega)]
        exact congrArg some (Prod.ext (by simp; omega) (by simp; omega))
  · rintro ⟨_|p,rfl⟩
    · rw [tag]
      split <;> simp_all [st]
    · have h := (packRange n i _).mpr ⟨p,rfl⟩
      simp only [st] at h
      change (pack n i p).1 ≤ n
      omega

def g (n : Nat) : U → U
  | root => root
  | x i => x i
  | y i j => y i (tag n i j)
  | z i p => z i (pack n i p)

lemma gInj (n : Nat) : Function.Injective (g n) := by
  intro a c
  cases a <;> cases c <;> simp [g]
  · rintro rfl h
    exact ⟨rfl,tagInj _ _ h⟩
  · rintro rfl h
    exact ⟨rfl,packInj _ _ h⟩

lemma gMem (n : Nat) (a c : U) : rel (g n a) (g n c) ↔ rel a c := by
  cases a <;> cases c <;> simp [g,rel]
  rename_i i j k p
  by_cases h : i = k
  · subst k
    exact fun _ => (tagInj n i).eq_iff (a := j) (b := some p)
  · simp [h]

lemma gRange (n : Nat) (a : U) : st n a ↔ ∃ c, g n c = a := by
  constructor
  · cases a with
    | root => exact fun _ => ⟨root,rfl⟩
    | x i => exact fun _ => ⟨x i,rfl⟩
    | y i j =>
      intro h
      obtain ⟨q,rfl⟩ := (tagRange n i j).mp h
      exact ⟨y i q,rfl⟩
    | z i p =>
      intro h
      obtain ⟨q,rfl⟩ := (packRange n i p).mp h
      exact ⟨z i q,rfl⟩
  · rintro ⟨c,rfl⟩
    cases c with
    | root | x => trivial
    | y i j => exact (tagRange n i _).mpr ⟨j,rfl⟩
    | z i p => exact (packRange n i _).mpr ⟨p,rfl⟩

lemma fixed (n : Nat) (a : U) (h : st n a) : g (n+1) a = a := by
  cases a with
  | root | x => rfl
  | y i j =>
    cases j <;> simp only [st] at h
    · simp [g,tag,show i < n+1 by omega]
    · rename_i p
      simp [g,tag,pack,show p.1 < n+1 by omega]
  | z i p =>
    simp only [st] at h
    simp [g,pack,show p.1 < n+1 by omega]

lemma full : FullReflecting M := by
  rintro f r ⟨n,h⟩ t
  change Nat at n
  have eq : g (n+1) ∘ r = r := funext fun i => fixed n _ (h i)
  refine ⟨n+1,fun i => (gRange _ _).mpr ⟨r i,fixed n _ (h i)⟩,?_⟩
  have p := (isoSat M (n+1) (g (n+1)) (gInj _) (gMem _) (gRange _) f r).mpr t
  exact Eq.mp (congrArg (fun s : Nat → U => SatStage M (n+1) s f) eq) p

lemma nonElem (n : Nat) : ¬ SigmaElemStage 1 M n := by
  intro e
  let a := y n (some (n,0))
  have p := (e (.ex (.mem 1 0)) (fun _ => a) (.ex (.of_delta0 trivial))
    (fun _ => show n ≤ n from le_rfl)).mpr ⟨z n (n,0),rfl,rfl⟩
  change ∃ w, st n w ∧ rel a w at p
  obtain ⟨w,s,m⟩ := p
  cases w <;> simp [rel,a] at m
  rcases m with ⟨rfl,rfl⟩
  simp [st] at s

def graph : SetForm :=
  .all (.imp (.imp (.mem 2 1) (.imp (.bAll 1 (.eq 0 3)) (.mem 1 0))) .bot)

lemma graphSat (i : Nat) (a : U) :
    SatFull M (extendEnv (extendEnv (fun _ => root) (x i)) a) graph ↔ a = y i none := by
  change (∀ w : U, (rel (x i) a → (∀ v, rel v a → v = x i) → rel a w) → False) ↔ _
  constructor
  · intro h
    have m : rel (x i) a := by
      by_contra q
      exact h root fun t => (q t).elim
    have u (v) (t : rel v a) : v = x i := by
      by_contra q
      exact h root fun _ s => (q (s v t)).elim
    cases a with
    | root => simpa using u (x (i+1)) trivial
    | x | z => contradiction
    | y k j =>
      change i = k at m
      subst k
      cases j with
      | none => rfl
      | some p => exact (h (z i p) fun _ _ => ⟨rfl,rfl⟩).elim
  · rintro rfl w t
    have q := t rfl (by intro v; cases v <;> simp [rel])
    cases w <;> simp [rel] at q

lemma fails : ¬ SigmaCollection 2 M ∧ ¬ SigmaAdmissible 2 M := by
  have d : IsSigma 2 graph := .of_pi (.all (.of_delta0 (by simp [IsDelta0])))
  have b : BoundedEnv M (fun _ => root) := ⟨(0 : Nat),fun _ => trivial⟩
  have t : ∀ a : M.Univ, M.mem a root →
      ∃ c : M.Univ, SatFull M (extendEnv (extendEnv (fun _ => root) a) c) graph ∧
        ∀ w, SatFull M (extendEnv (extendEnv (fun _ => root) a) w) graph → w = c := by
    intro a m
    change U at a
    change rel a root at m
    cases a <;> try contradiction
    rename_i i
    exact ⟨y i none,(graphSat i _).mpr rfl,fun w => (graphSat i w).mp⟩
  constructor
  · intro c
    obtain ⟨n,h⟩ := c graph _ root d b (fun a m => (t a m).imp fun _ q => q.1)
    obtain ⟨w,s,q⟩ := h (x n) trivial
    have e := (graphSat n w).mp q
    subst w
    exact Nat.lt_irrefl n s
  · intro c
    obtain ⟨n,h⟩ := c graph _ root d b t
    exact Nat.lt_irrefl n (h (x n) (y n none) trivial ((graphSat n _).mpr rfl))

lemma wf : WellFounded M.mem := by
  refine Subrelation.wf ?_ (measure rank).wf
  · intro a c h
    change rank a < rank c
    change rel a c at h
    cases a <;> cases c <;> simp [rel,rank] at *

end OMA.Aux_mo_431655

open OMA.Aux_mo_431655

theorem OMA.solution : type_of% @OMA.S_mo_431655.main := by
  have p : ∀ k, PiReflecting k M := fun _ f r _ => full f r
  refine ⟨fun H b _ => ⟨zero H b, fun e =>
    ⟨fun f r d => (up e f).1 d r, fun f r d => (up e f).2 d r⟩, bridge H b⟩,
    positive, bare, M, wf, full, p, (bare M (p 2)).1, (bare M (p 2)).2,
    fails.1, fails.2, nonElem, ?_⟩
  intro e
  exact fails.1 (positive 1 M e).1
