import OMAStatements.S_mo_401551
import Mathlib

-- Problem: mo-401551
-- Upstream: https://mathoverflow.net/questions/401551
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_401551
open OMA.S_mo_401551
variable {R : GradedCommRing} (M : GradedMod R) {n m k : Int}

instance (n : Int) : Zero (M.comp n) := ⟨M.zero n⟩
instance (n : Int) : Add (M.comp n) := ⟨M.add⟩
instance (n : Int) : Neg (M.comp n) := ⟨M.neg⟩

def reg (R : GradedCommRing) : GradedMod R where
  comp := R.comp
  add := R.add
  zero := R.zero
  neg := R.neg
  smul := R.mul
  add_assoc := R.add_assoc
  add_comm := R.add_comm
  zero_add := R.zero_add
  add_neg := R.add_neg
  one_smul := R.one_mul
  mul_smul := R.mul_assoc
  smul_add := R.mul_add
  add_smul := R.add_mul


instance (R : GradedCommRing) (n : Int) : Zero (R.comp n) := ⟨R.zero n⟩
instance (R : GradedCommRing) (n : Int) : Add (R.comp n) := ⟨R.add⟩
instance (R : GradedCommRing) (n : Int) : Neg (R.comp n) := ⟨R.neg⟩

lemma cancelM (x y z : M.comp n) (h : x+y = x+z) : y = z := by
  have t := congrArg (M.add (M.neg x)) h
  change M.add _ (M.add x y) = M.add _ (M.add x z) at t
  rw [← M.add_assoc,← M.add_assoc,M.add_comm (M.neg x),M.add_neg,M.zero_add,M.zero_add] at t
  exact t

lemma rightZ (x : M.comp n) : x + 0 = x := (M.add_comm _ _).trans (M.zero_add x)
lemma idemM (x : M.comp n) (h : x+x = x) : x = 0 :=
  cancelM M x _ _ (h.trans (rightZ M x).symm)
lemma invM (x y : M.comp n) (h : x+y = 0) : y = -x :=
  cancelM M x _ _ (h.trans (M.add_neg x).symm)

def act (n : Int) (r : R.comp (n-m)) (x : M.comp m) : M.comp n :=
  castComp (Int.sub_add_cancel n m) (M.smul r x)

lemma ca (h : m = n) (x y : M.comp m) :
    castComp h (x+y) = castComp h x + castComp h y := by cases h; rfl

lemma aa (r : R.comp (n-m)) (x y : M.comp m) :
    act M n r (x+y) = act M n r x + act M n r y := by
  unfold act
  rw [← ca M]; exact congrArg (castComp _) (M.smul_add r x y)

lemma ap (r s : R.comp (n-m)) (x : M.comp m) :
    act M n (r+s) x = act M n r x + act M n s x := by
  unfold act
  rw [← ca M]; exact congrArg (castComp _) (M.add_smul r s x)

lemma za (x : M.comp m) : act M n 0 x = 0 := by
  apply idemM M
  rw [← ap]; exact congrArg (fun r => act M n r x) (R.zero_add _)

lemma az (r : R.comp (n-m)) : act M n r (0 : M.comp m) = 0 := by
  apply idemM M
  rw [← aa]; exact congrArg (act M n r) (M.zero_add _)

lemma assoc (r : R.comp (n-m)) (s : R.comp (m-k)) (x : M.comp k) :
    act M n r (act M m s x) =
    act M n (castComp (show n-m+(m-k) = n-k by omega) (R.mul r s)) x := by
  have aux : ∀ {a b c d e : Int} (h : b+k = c) (i : a+c = n) (j : a+b = d)
      (l : d+k = n) (u : R.comp a) (v : R.comp b),
      castComp i (M.smul u (castComp h (M.smul v x))) =
      castComp l (M.smul (castComp j (R.mul u v)) x) := by
    intro a b c d e h i j l u v
    subst c d n
    exact (M.mul_smul u v x).symm.trans (by
      rfl)
  exact aux (e := 0) _ _ _ _ r s


lemma undo (r : R.comp (n-m)) (s : R.comp (m-n))
    (h : castComp (show m-n+(n-m) = 0 by omega) (R.mul s r) = R.one)
    (x : M.comp m) : act M m s (act M n r x) = x := by
  rw [assoc]
  have aux : ∀ {a : Int} (u : R.comp a) (e : a = 0) (f : a = m-m),
      castComp e u = R.one → act M m (castComp f u) x = x := by
    intro a u e f hu
    subst a
    change u = R.one at hu
    subst u
    have t : ∀ {b : Int} (i : 0 = b) (j : b+m = m),
        castComp j (M.smul (castComp i R.one) x) = x := by
      intro b i j; subst b; exact M.one_smul x
    exact t f _
  exact aux _ _ _ h

lemma inv (F : IsGradedField R) (r : R.comp (n-m)) (hr : r ≠ 0) :
    ∃ s : R.comp (m-n), castComp (show m-n+(n-m) = 0 by omega) (R.mul s r) = R.one := by
  obtain ⟨s,_,hs⟩ := F.2 _ r hr
  have t : ∀ {b : Int} (i : -(n-m) = b) (j : b+(n-m) = 0),
      castComp j (R.mul (castComp i s) r) = R.one := by
    intro b i j; subst b; exact hs
  exact ⟨_, t (show -(n-m) = m-n by omega) _⟩

lemma fzero {l : Nat} (f : Fin l → M.comp n) (h : ∀ i, f i = 0) :
    finSum M n l f = 0 := by
  induction l with
  | zero => rfl
  | succ l ih => rw [finSum,ih _ (fun i => h i.castSucc)]; exact (M.zero_add _).trans (h _)

lemma singleF {l : Nat} (f : Fin l → M.comp n) (j : Fin l)
    (h : ∀ i, i ≠ j → f i = 0) : finSum M n l f = f j := by
  induction l with
  | zero => exact j.elim0
  | succ l ih =>
    rw [finSum]
    by_cases e : j = Fin.last l
    · subst j
      rw [fzero M _ (fun i => h _ (by intro u; have t := congrArg Fin.val u; change i.val = l at t; omega))]; exact M.zero_add _
    · let i : Fin l := ⟨j.val,by have t : j.val ≠ l := fun u => e (Fin.ext u); omega⟩
      have g : i.castSucc = j := by ext; rfl
      rw [h _ (Ne.symm e),ih _ i (fun a ha => h _ (by intro u; apply ha; exact Fin.ext (congrArg (Fin.val (n := l+1)) u))),g]
      exact rightZ M _

lemma fmap {N : GradedMod R} {l : Nat} (f : Fin l → M.comp n) (p : M.comp n → N.comp m)
    (hz : p 0 = 0) (ha : ∀ x y, p (x+y) = p x + p y) :
    p (finSum M n l f) = finSum N m l (fun i => p (f i)) := by
  induction l with
  | zero => exact hz
  | succ l ih =>
    rw [finSum,finSum]
    exact (ha _ _).trans (congrArg (fun z => N.add z _) (ih _))

abbrev V := Sigma M.comp
variable {l : Nat} (b : Fin l → V M)
def total (n : Int) (c : ∀ i, R.comp (n-(b i).1)) :=
  linComb M (fun i => (b i).1) (fun i => (b i).2) n c

def spanG (n : Int) (x : M.comp n) := ∃ c, total M b n c = x

lemma sz : spanG M b n 0 :=
  ⟨fun _ => 0,fzero M _ (fun _ => za M _)⟩

lemma sa {x y : M.comp n} (hx : spanG M b n x) (hy : spanG M b n y) :
    spanG M b n (x+y) := by
  obtain ⟨c,rfl⟩ := hx
  obtain ⟨d,rfl⟩ := hy
  refine ⟨fun i => c i+d i,?_⟩
  induction l with
  | zero => exact (M.zero_add _).symm
  | succ l ih =>
    have t := ih (fun i => b i.castSucc) (fun i => c i.castSucc) (fun i => d i.castSucc)
    unfold total linComb at *
    rw [finSum,finSum,finSum,t]
    have a := ap M (c (Fin.last l)) (d (Fin.last l)) (b (Fin.last l)).2
    unfold act at a
    rw [a]
    have exch : ∀ w x y z : M.comp n,
        M.add (M.add w x) (M.add y z) = M.add (M.add w y) (M.add x z) :=
      fun w x y z => by rw [M.add_assoc,← M.add_assoc x,M.add_comm x y,M.add_assoc y,← M.add_assoc w]
    exact exch _ _ _ _

lemma sn {x : M.comp n} (hx : spanG M b n x) : spanG M b n (-x) := by
  obtain ⟨c,rfl⟩ := hx
  refine ⟨fun i => -c i,invM M _ _ ?_⟩
  induction l with
  | zero => exact M.zero_add _
  | succ l ih =>
    have t := ih (fun i => b i.castSucc) (fun i => c i.castSucc)
    have a : ∀ (u v w z : M.comp n), u+w = 0 → v+z = 0 →
        M.add (M.add u v) (M.add w z) = 0 := by
      intro u v w z h g
      change M.add u w = _ at h
      rw [M.add_assoc,← M.add_assoc v,M.add_comm v w,M.add_assoc w,← M.add_assoc u,h]
      exact (M.zero_add _).trans g
    apply a _ _ _ _ t
    erw [← ap]; exact (congrArg (fun r => act M n r (b (Fin.last l)).2)
      (R.add_neg (c (Fin.last l)))).trans (za M _)

lemma closed (r : R.comp (n-m)) {x : M.comp m} (hx : spanG M b m x) :
    spanG M b n (act M n r x) := by
  obtain ⟨c,rfl⟩ := hx
  refine ⟨fun i => castComp (by omega) (R.mul r (c i)),?_⟩
  unfold total linComb
  rw [fmap M (N := M) _ (act M n r) (az M r) (aa M r)]
  exact congrArg (finSum M n l) (funext fun i => (assoc M r (c i) (b i).2).symm)

def indep := ∀ n c, total M b n c = 0 → ∀ i, c i = 0

def inside (x : V M) := spanG M b x.1 x.2

def spike {l : Nat} {C : Fin l → Type} (z : ∀ i, C i) (j : Fin l) (x : C j) (i : Fin l) : C i :=
  if e : j = i then e ▸ x else z i

lemma member (i : Fin l) (r : R.comp (n-(b i).1)) :
    spanG M b n (act M n r (b i).2) := by
  refine ⟨spike (fun _ => 0) i r,?_⟩
  unfold total linComb
  rw [singleF M _ i]
  · simp [spike,act]
  · intro j h; simp only [spike,dif_neg (Ne.symm h)]; exact za M _

lemma unitAct (x : M.comp m) : ∃ r : R.comp (m-m), act M m r x = x := by
  have t : ∀ {a : Int} (h : 0 = a) (j : a+m = m),
      castComp j (M.smul (castComp h R.one) x) = x := by
    intro a h j; subst a; exact M.one_smul x
  exact ⟨_, t (show 0 = m-m by omega) _⟩

lemma own (i : Fin l) : inside M b (b i) := by
  obtain ⟨r,h⟩ := unitAct M (b i).2
  have t := member M b i r; rw [h] at t; exact t

lemma cover {p : Nat} (a : Fin p → V M) (h : ∀ i, inside M b (a i)) :
    ∀ {x}, spanG M a n x → spanG M b n x := by
  rintro _ ⟨c,rfl⟩
  induction p with
  | zero => exact sz M b
  | succ p ih => exact sa M b (ih (fun i => a i.castSucc) (fun i => h i.castSucc)
      (fun i => c i.castSucc)) (closed M b _ (h (Fin.last p)))

lemma extend (F : IsGradedField R) (a : Fin (l+1) → V M)
    (hi : indep M (fun i : Fin l => a i.castSucc))
    (ho : ¬ inside M (fun i : Fin l => a i.castSucc) (a (Fin.last l))) :
    indep M a := by
  intro n c hc
  change total M (fun i : Fin l => a i.castSucc) n (fun i => c i.castSucc) +
    act M n (c (Fin.last l)) (a (Fin.last l)).2 = 0 at hc
  let j := Fin.last l
  let p := fun i : Fin l => a i.castSucc
  have hz : c j = 0 := by
    apply Classical.byContradiction; intro hn
    obtain ⟨s,hs⟩ := inv F (c j) hn
    have ht : spanG M p n (act M n (c j) (a j).2) := by
      have q := invM M _ _ hc
      rw [q]; exact sn M p ⟨fun i => c i.castSucc,rfl⟩
    have t := closed M p s ht
    rw [undo M _ _ hs] at t
    exact ho t
  change c (Fin.last l) = 0 at hz
  rw [hz, za, rightZ] at hc
  exact Fin.lastCases hz (hi n (fun i => c i.castSucc) hc)

lemma extractB (F : IsGradedField R) :
    ∃ (p : Nat) (a : Fin p → V M), indep M a ∧ ∀ i, inside M a (b i) := by
  induction l with
  | zero => exact ⟨0,b,fun _ _ _ i => i.elim0,fun i => i.elim0⟩
  | succ l ih =>
    obtain ⟨p,a,hi,ha⟩ := ih (fun i => b i.castSucc)
    let x := b (Fin.last l)
    by_cases h : inside M a x
    · exact ⟨p,a,hi,Fin.lastCases h ha⟩
    let u : Fin (p+1) → V M := Fin.lastCases x a
    have e : (fun i : Fin p => u i.castSucc) = a := by funext i; simp [u]
    have f : u (Fin.last p) = x := by simp [u]
    refine ⟨_,u,extend M F u (e.symm ▸ hi) (by rw [e,f]; exact h), ?_⟩
    have sub : ∀ i, inside M u (a i) := by
      intro i; rw [← congrFun e i]; exact own M u _
    apply Fin.lastCases
    · change inside M u x; rw [← f]; exact own M u _
    · intro i; exact cover M u a sub (ha i)

lemma free (F : IsGradedField R) (h : IsFinGenGradedMod R M) : IsFreeFinGradedMod R M := by
  obtain ⟨l,d,g,hg⟩ := h
  let a : Fin l → V M := fun i => ⟨d i,g i⟩
  obtain ⟨p,u,hi,hu⟩ := extractB M a F
  refine ⟨p,fun i => (u i).1,fun i => (u i).2,?_,?_⟩
  · intro n x
    obtain ⟨c,hc⟩ := hg n x

    have hx : spanG M a n x := ⟨c,hc⟩

    exact cover M u a hu hx
  · intro n c hc

    exact hi n c hc

variable {M}
lemma transport {C : Int → Type} (P : ∀ i, C i → Prop) (h : m = n) {x : C m}
    (hx : P m x) : P n (castComp h x) := by cases h; exact hx

lemma raw {C : Int → Type} (P : ∀ i, C i → Prop) {h : m = n} {x : C m}
    (hx : P n (castComp h x)) : P m x := by cases h; exact hx

lemma simple (F : IsGradedField R) : IsSimpleGraded R := by
  refine ⟨F.1,fun I => ?_⟩
  by_cases h : I.mem 0 R.one
  · exact .inr h
  left
  intro n x hx
  apply Classical.byContradiction; intro hn
  obtain ⟨y,_,hy⟩ := F.2 n x hn
  exact h (hy ▸ transport I.mem (Int.add_left_neg n) (I.mul_mem y hx))

lemma leftInv (S : IsSimpleGraded R) (x : R.comp n) (hx : x ≠ 0) :
    ∃ y : R.comp (-n), castComp (Int.add_left_neg n) (R.mul y x) = R.one := by
  let a : Fin 1 → V (reg R) := fun _ => ⟨n,x⟩
  let P := fun i z => spanG (reg R) a i z
  let I : GradedIdeal R := {
    mem := P
    zero_mem := fun i => sz _ _
    add_mem := fun h k => sa _ _ h k
    neg_mem := fun h => sn _ _ h
    mul_mem := by
      intro i j r z hz
      have aux : ∀ {u : Int} (e : i = u-j) (f : i+j = u),
          act (reg R) u (castComp e r) z = castComp f (R.mul r z) := by
        intro u e f
        have t : ∀ {v : Int} (g : i = v) (w : v+j = u),
            castComp w (R.mul (castComp g r) z) = castComp f (R.mul r z) := by
          intro v g w; subst v; rfl
        exact t e _
      have t := closed (reg R) a (castComp (show i = i+j-j by omega) r) hz
      rw [aux _ rfl] at t
      exact t }
  rcases S.2 I with h|h
  · exact (hx (h n x (own (reg R) a 0))).elim
  change ∃ c, total (reg R) a 0 c = R.one at h
  obtain ⟨c,hc⟩ := h
  unfold total linComb at hc
  rw [finSum,finSum,(reg R).zero_add] at hc
  have t : ∀ {i : Int} (e : i = -n) (f : i+n = 0) (r : R.comp i),
      castComp f (R.mul r x) = R.one →
      castComp (Int.add_left_neg n) (R.mul (castComp e r) x) = R.one := by
    intro i e f r; subst i; exact id
  exact ⟨_, t (by change 0-n = -n; omega) _ (c 0) hc⟩

def prodS (a b : Sigma R.comp) : Sigma R.comp := ⟨_,R.mul a.2 b.2⟩

lemma eqS {C : Int → Type} {x : C m} {y : C n} (e : m = n) :
    Sigma.mk m x = Sigma.mk n y ↔ castComp e x = y := by
  cases e; simp [castComp]

lemma mz (x : R.comp m) : R.mul x (R.zero n) = R.zero _ := by
  apply idemM (reg R)
  exact (R.mul_add x _ _).symm.trans (congrArg (R.mul x) (R.zero_add _))

lemma zm (x : R.comp m) : R.mul (R.zero n) x = R.zero _ := by
  apply idemM (reg R)
  exact (R.add_mul _ _ x).symm.trans (congrArg (fun z => R.mul z x) (R.zero_add _))

lemma cz (e : m = n) : castComp e (R.zero m) = R.zero n := by cases e; rfl

lemma fieldOf (S : IsSimpleGraded R) : IsGradedField R := by
  refine ⟨S.1,fun n x hx => ?_⟩
  obtain ⟨y,hy⟩ := leftInv S x hx
  have yn : y ≠ R.zero _ := by
    intro e; rw [e,zm,cz] at hy; exact S.1 hy.symm
  obtain ⟨z,hz⟩ := leftInv S y yn
  refine ⟨y,?_,hy⟩
  have e : Sigma.mk _ z = Sigma.mk _ x := by
    calc
      _ = prodS ⟨_,z⟩ ⟨_,R.one⟩ := ((eqS (Int.add_zero _)).2 (R.mul_one z)).symm
      _ = prodS ⟨_,z⟩ ⟨_,R.mul y x⟩ := by rw [(eqS _).2 hy]
      _ = prodS ⟨_,R.mul z y⟩ ⟨_,x⟩ := ((eqS _).2 (R.mul_assoc z y x)).symm
      _ = prodS ⟨_,R.one⟩ ⟨_,x⟩ := by rw [(eqS _).2 hz]
      _ = _ := (eqS _).2 (R.one_mul x)
  apply (eqS _).1
  change prodS ⟨_,x⟩ ⟨_,y⟩ = _
  rw [← e]
  exact (eqS _).2 hz

lemma qgen (I : GradedIdeal R) : IsFinGenGradedMod R (quotMod R I) := by
  refine ⟨1,fun _ => 0,fun _ => Quotient.mk (quotSetoid R I 0) R.one,?_⟩
  intro n x
  induction x using Quotient.inductionOn with
  | _ x =>
    refine ⟨fun _ => castComp (show n = n-0 by omega) x,?_⟩
    unfold linComb
    rw [finSum,finSum,(quotMod R I).zero_add]
    have t : ∀ {i : Int} (e : n = i) (f : i+0 = n),
        castComp (C := (quotMod R I).comp) f
          (Quotient.mk (quotSetoid R I _) (R.mul (castComp e x) R.one)) =
          Quotient.mk (quotSetoid R I n) x := by
      intro i e f; subst i
      have u : ∀ {j : Int} (h : j = n) (a : R.comp j),
          castComp (C := (quotMod R I).comp) h (Quotient.mk (quotSetoid R I _) a) =
          Quotient.mk (quotSetoid R I n) (castComp h a) := by
        intro j h a; subst j; rfl
      rw [u]; exact congrArg (Quotient.mk _) (R.mul_one x)
    exact t _ _

lemma qzero (I : GradedIdeal R) (x : R.comp n) :
    Quotient.mk (quotSetoid R I n) x = (quotMod R I).zero n ↔ I.mem n x := by
  rw [show (quotMod R I).zero n = Quotient.mk (quotSetoid R I n) (R.zero n) from rfl]
  refine Iff.trans ⟨Quotient.exact,Quotient.sound⟩ ?_
  change I.mem n (x + - (0 : R.comp n)) ↔ _
  have h : -(0 : R.comp n) = 0 := (R.zero_add _).symm.trans (R.add_neg _)
  rw [h]; erw [rightZ (reg R)]

lemma annih (I : GradedIdeal R) (r : R.comp n) (hr : I.mem n r)
    (x : (quotMod R I).comp m) :
    (quotMod R I).smul r x = (quotMod R I).zero _ := by
  induction x using Quotient.inductionOn with
  | _ x =>
    apply (qzero I (R.mul r x)).2
    apply raw I.mem (h := Int.add_comm n m)
    rw [R.graded_comm]
    split
    · exact I.mul_mem x hr
    · exact I.neg_mem (I.mul_mem x hr)

lemma qsimple (I : GradedIdeal R) (h : IsFreeFinGradedMod R (quotMod R I)) :
    (∀ n x, I.mem n x → x = R.zero n) ∨ I.mem 0 R.one := by
  obtain ⟨l,d,b,hg,hi⟩ := h
  cases l with
  | zero =>
    right
    apply (qzero I R.one).1
    obtain ⟨c,hc⟩ := hg 0 (Quotient.mk (quotSetoid R I 0) R.one)
    exact hc.symm
  | succ l =>
    left
    intro n x hx
    let j : Fin (l+1) := 0
    let t := n+d j
    have e : n = t-d j := by unfold t; omega
    let c : ∀ i, R.comp (t-d i) := spike (fun _ => 0) j (castComp e x)
    have hc : ∀ i, I.mem _ (c i) := by
      intro i
      by_cases h : i = j
      · subst i; unfold c; simp only [spike, ↓reduceDIte]; exact transport I.mem e hx
      · unfold c; simp only [spike,dif_neg (Ne.symm h)]; exact I.zero_mem _
    have hz : linComb (quotMod R I) d b t c = (quotMod R I).zero t := by
      apply fzero
      intro i
      rw [annih I _ (hc i)]
      exact transport (fun a z => z = (quotMod R I).zero a) _ rfl
    have u := hi t c hz j
    unfold c at u
    simp only [spike, ↓reduceDIte] at u
    exact raw (fun a z => z = R.zero a) u

lemma nzmul (F : IsGradedField R) {x : R.comp n} {y : R.comp m}
    (hx : x ≠ R.zero _) (hy : y ≠ R.zero _) : R.mul x y ≠ R.zero _ := by
  obtain ⟨z,_,hz⟩ := F.2 _ x hx
  intro h
  have t : Sigma.mk _ y = Sigma.mk _ (R.zero m) := by
    calc
      _ = prodS ⟨_,R.one⟩ ⟨_,y⟩ := ((eqS _).2 (R.one_mul y)).symm
      _ = prodS ⟨_,R.mul z x⟩ ⟨_,y⟩ := by rw [(eqS _).2 hz]
      _ = Sigma.mk _ (R.mul z (R.mul x y)) := (eqS _).2 (R.mul_assoc z x y)
      _ = _ := by rw [h,mz]; exact (eqS (by omega)).2 (cz _)
  exact hy ((eqS rfl).1 t)


lemma parity (F : IsGradedField R) (x : R.comp n) (hx : x ≠ R.zero _)
    (h : R.add R.one R.one ≠ R.zero _) : n % 2 = 0 := by
  apply Classical.byContradiction; intro hn
  obtain ⟨y,hy,hz⟩ := F.2 _ x hx
  have t := R.graded_comm x y
  have odd : n * (-n) % 2 ≠ 0 := by
    rw [Int.mul_emod]; have : n % 2 = 1 := by omega
    have u : (-n) % 2 = 1 := by omega
    rw [this,u]; decide
  simp only [beq_iff_eq,odd, ↓reduceIte] at t
  have u : ∀ {a : Int} (e : a = 0) (z : R.comp a),
      castComp e (R.neg z) = R.neg (castComp e z) := by
    intro a e z; subst a; rfl
  have v := congrArg (castComp (C := R.comp) (Int.add_left_neg n)) t
  rw [u,hz] at v
  have cc : ∀ {a b : Int} (i : a = b) (j : b = 0) (z : R.comp a),
      castComp j (castComp i z) = castComp (i.trans j) z := by
    intro a b i j z; subst a; rfl
  rw [cc,hy] at v
  exact h ((congrArg (R.add R.one) v).trans (R.add_neg _))

lemma valCast {P : Int → Bool → Prop} (e : m = n) (x : {b // P m b}) :
    (castComp (C := fun i => {b // P i b}) e x).1 = x.1 := by cases e; rfl

lemma dualFree (d : Int) (hd : d ≠ 0) (l : Nat) (g : Fin l → Int) :
    IsFreeFinGradedMod (dualNumbersF2 d hd) (baseChangeDual d hd l g) := by
  let D := dualNumbersF2 d hd
  let B := baseChangeDual d hd l g
  let b : ∀ i, B.comp (g i) := fun i j =>
    ⟨decide (i = j),fun h => Or.inl (by rw [of_decide_eq_true h,Int.sub_self])⟩
  have evalB : ∀ n (c : B.comp n), linComb B g b n c = c := by
    intro n c
    funext j
    unfold linComb
    rw [fmap B (N := reg D) _ (fun x => x j) rfl (fun _ _ => rfl)]
    erw [singleF (reg D) _ j]
    · have hcast : ∀ {p q : Int} (e : p = q) (x : B.comp p),
          ((castComp e x) j).1 = (x j).1 := by intro p q e x; cases e; rfl
      apply Subtype.ext
      change ((castComp (C := B.comp) _ (B.smul (c j) (b j))) j).1 = _
      rw [hcast]
      change (castComp (C := D.comp) _ (D.mul (c j) (b j j))).1 = _
      erw [valCast (P := fun i v => v = true → i = 0 ∨ i = d)]
      simp [D,dualNumbersF2,b]
    · intro i hi
      have hcast : ∀ {p q : Int} (e : p = q) (x : B.comp p),
          ((castComp e x) j).1 = (x j).1 := by intro p q e x; cases e; rfl
      apply Subtype.ext
      change ((castComp (C := B.comp) _ (B.smul (c i) (b i))) j).1 = false
      rw [hcast]
      change (castComp (C := D.comp) _ (D.mul (c i) (b i j))).1 = _
      erw [valCast (P := fun i v => v = true → i = 0 ∨ i = d)]
      simp [D,dualNumbersF2,b,hi]

  refine ⟨l,g,b,fun n x => ⟨x,evalB n x⟩,?_⟩
  intro n c h i
  exact congrFun ((evalB n c).symm.trans h) i

end OMA.Aux_mo_401551

open OMA.S_mo_401551 OMA.Aux_mo_401551

theorem OMA.solution : type_of% @OMA.S_mo_401551.main := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro R h
    have q : (∀ I, IsFreeFinGradedMod R (quotMod R I)) → IsGradedField R :=
      fun f => fieldOf ⟨h,fun I => qsimple I (f I)⟩
    exact ⟨⟨simple,fieldOf⟩,⟨fun F I => free _ F (qgen I),q⟩,
      ⟨fun F M => free M F,fun f => q fun I => f _ (qgen I)⟩⟩
  · intro R F
    refine ⟨fun x y => R.graded_comm x y,fun x hx => ?_,?_⟩
    · obtain ⟨y,h,_⟩ := F.2 _ x hx
      exact ⟨y,h⟩
    let P := fun i => ∃ x : R.comp i, x ≠ R.zero i
    have negP : ∀ {i}, P i → P (-i) := by
      rintro i ⟨x,hx⟩
      obtain ⟨y,hy,_⟩ := F.2 _ x hx
      refine ⟨y,fun e => F.1 ?_⟩
      rw [← hy,e,mz,cz]
    have addP : ∀ {i j}, P i → P j → P (i+j) := by
      rintro i j ⟨x,hx⟩ ⟨y,hy⟩
      exact ⟨_,nzmul F hx hy⟩
    let Q := fun d : Nat => d > 0 ∧ P (d : Int)
    by_cases h : ∃ d, Q d
    · right
      have least : ∀ a, Q a → ∃ d, Q d ∧ ∀ b, Q b → d ≤ b := by
        intro a
        induction a using Nat.strongRecOn with
        | ind a ih =>
          intro ha
          by_cases t : ∃ b, b < a ∧ Q b
          · obtain ⟨b,hb,hq⟩ := t
            exact ih b hb hq
          · exact ⟨a,ha,fun b hb => Nat.le_of_not_gt (fun e => t ⟨b,e,hb⟩)⟩
      obtain ⟨a,ha⟩ := h
      obtain ⟨d,⟨hd,hp⟩,hm⟩ := least a ha
      refine ⟨d,hd,hp,?_,?_⟩
      · have multiples : ∀ z : Int, P (d*z) := by
          have natM : ∀ k : Nat, P ((d : Int)*k) := by
            intro k
            induction k with
            | zero => rw [Int.natCast_zero, Int.mul_zero]; exact ⟨R.one,F.1⟩
            | succ k ih =>
              rw [Int.natCast_succ,Int.mul_add,Int.mul_one]
              exact addP ih hp
          intro z
          cases z with
          | ofNat k => exact natM k
          | negSucc k =>
            rw [Int.negSucc_eq,Int.mul_neg]
            exact negP (natM (k+1))
        intro n
        constructor
        · intro hn
          have hr : P (n % d) := by
            rw [Int.emod_def,Int.sub_eq_add_neg]
            exact addP hn (negP (multiples _))
          apply Int.dvd_of_emod_eq_zero
          have lo := Int.emod_nonneg n (show (d : Int) ≠ 0 by omega)
          have hi := Int.emod_lt_of_pos n (show (d : Int) > 0 by omega)
          apply Classical.byContradiction
          intro hnz
          have u := hm (n % d).toNat ⟨by omega,by rw [Int.toNat_of_nonneg lo]; exact hr⟩
          omega
        · rintro ⟨z,rfl⟩
          exact multiples z
      · intro hh
        obtain ⟨x,hx⟩ := hp
        have := parity F x hx hh
        omega
    · left
      intro n hn x
      apply Classical.byContradiction
      intro hx
      apply h
      by_cases t : n > 0
      · exact ⟨n.toNat,by omega,by rw [Int.toNat_of_nonneg (by omega)]; exact ⟨x,hx⟩⟩
      · exact ⟨(-n).toNat,by omega,by rw [Int.toNat_of_nonneg (by omega)]; exact negP ⟨x,hx⟩⟩
  · intro d hd
    have h : ¬ ((∀ n x, (dualEpsIdeal d hd).mem n x → x = (dualNumbersF2 d hd).zero n) ∨
        (dualEpsIdeal d hd).mem 0 (dualNumbersF2 d hd).one) := by
      rintro (e|e)
      · have t := e d ⟨true,fun _ => Or.inr rfl⟩ (fun _ => rfl)
        exact Bool.noConfusion (congrArg Subtype.val t)
      · exact hd (e rfl).symm
    exact ⟨dualFree d hd,fun F => h ((simple F).2 _),fun f => h (qsimple _ f)⟩
  · refine ⟨⟨fun e => Bool.noConfusion (congrArg Subtype.val e),?_⟩,?_⟩
    · rintro n ⟨b,h⟩ hn
      cases b
      · exact (hn rfl).elim
      · obtain rfl := h rfl
        exact ⟨concentratedF2.one,rfl,rfl⟩
    · rintro n hn ⟨b,h⟩
      cases b
      · rfl
      · exact (hn (h rfl)).elim
  · intro d _
    refine ⟨⟨fun e => Bool.noConfusion (congrArg Subtype.val e),?_⟩,
      ⟨⟨true,fun _ => Int.dvd_refl _⟩,fun e => Bool.noConfusion (congrArg Subtype.val e)⟩⟩
    rintro n ⟨b,h⟩ hn
    cases b
    · exact (hn rfl).elim
    · refine ⟨⟨true,fun _ => Int.dvd_neg.mpr (h rfl)⟩,?_,?_⟩ <;>
        apply Subtype.ext <;>
        erw [valCast (P := fun i v => v = true → (d : Int) ∣ i)] <;> rfl
