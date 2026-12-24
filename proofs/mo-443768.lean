import OMAStatements.S_mo_443768
import Mathlib

-- Problem: mo-443768
-- Upstream: https://mathoverflow.net/questions/443768
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_443768
open OMA.S_mo_443768
variable {K : Type} [Field K]

def L (x t : K) : StrictTransform K :=
  ⟨((x,x*t*t,x*t), Quot.mk p2Rel ⟨(1,t*t,t), Or.inl one_ne_zero⟩),
   ⟨_, rfl, by dsimp; ring, by dsimp; ring, by dsimp; ring, by dsimp; ring⟩⟩

def R (y s : K) : StrictTransform K :=
  ⟨((y*s*s,y,y*s), Quot.mk p2Rel ⟨(s*s,1,s), Or.inr (Or.inl one_ne_zero)⟩),
   ⟨_, rfl, by dsimp; ring, by dsimp; ring, by dsimp; ring, by dsimp; ring⟩⟩

lemma cover (p : StrictTransform K) :
    (∃ x t, p = L x t) ∨ ∃ y, p = R y 0 := by
  obtain ⟨⟨⟨x,y,z⟩,q⟩,⟨⟨⟨a,b,c⟩,hn⟩,hq,h,i,k,j⟩⟩ := p
  try dsimp at hn h i k j hq
  subst q
  by_cases ha : a = 0
  · subst a
    simp at j
    subst c
    simp at hn h
    have hx : x = 0 := h.resolve_right hn
    subst x
    have hz : z = 0 := (mul_eq_zero.mp (k.symm.trans (mul_zero y))).resolve_right hn
    subst z
    right
    refine ⟨y, Subtype.ext (Prod.ext ?_ (Quot.sound ⟨b,hn,?_ ,?_,?_⟩))⟩
    all_goals simp [R]
  · left
    refine ⟨x,c/a, Subtype.ext (Prod.ext ?_ (Quot.sound ⟨a,ha,?_,?_,?_⟩))⟩
    · simp only [L, Prod.mk.injEq, true_and]
      constructor
      · field_simp
        linear_combination -a * h + x * j
      · field_simp
        linear_combination -i
    · simp
    · dsimp
      field_simp
      linear_combination j
    · dsimp
      field_simp

noncomputable def readDir {A : Type} (f : K → A) (d : A) : P2 K → A := by
  classical
  refine Quot.lift (fun v => if v.val.1 = 0 then d else f (v.val.2.2 / v.val.1)) ?_
  rintro u v ⟨c,hc,h,_,i⟩
  simp [h,i,hc,mul_div_mul_left _ _ hc]

def bundle : O_P1_neg2 K → StrictTransform K := by
  refine Quot.lift (Sum.elim (fun p => L p.1 p.2) (fun p => R p.1 p.2)) ?_
  rintro _ _ ⟨x,t,h,rfl,rfl⟩
  refine Subtype.ext (Prod.ext ?_ (Quot.sound ⟨t*t,mul_ne_zero h h,?_,?_,?_⟩))
  · change (x,x*t*t,x*t) = (t*t*x*t⁻¹*t⁻¹,t*t*x,t*t*x*t⁻¹)
    ext <;> field_simp
  all_goals dsimp; field_simp

noncomputable def back (p : StrictTransform K) : O_P1_neg2 K :=
  readDir (fun t => Quot.mk glueRel (.inl (p.val.1.1,t)))
    (Quot.mk glueRel (.inr (p.val.1.2.1,0))) p.val.2

lemma backL (x t : K) : back (L x t) = Quot.mk glueRel (.inl (x,t)) := by
  simp [back,readDir,L]

lemma backR (y : K) : back (R y 0) = Quot.mk glueRel (.inr (y,0)) := by
  simp [back,readDir,R]

lemma invB (q : O_P1_neg2 K) : back (bundle q) = q := by
  induction q using Quot.inductionOn with
  | _ u =>
    rcases u with ⟨x,t⟩ | ⟨y,s⟩
    · exact backL x t
    · by_cases h : s = 0
      · subst s
        exact backR y
      change back (R y s) = _
      simp [back,readDir,R,h]
      apply Quot.sound
      refine ⟨_,_,inv_ne_zero h,rfl,?_⟩
      simp only [inv_inv, Sum.inr.injEq, Prod.mk.injEq, and_true]
      field_simp

lemma nz (a b : K) (h : a ≠ 0 ∨ b ≠ 0) :
    a*a ≠ 0 ∨ b*b ≠ 0 ∨ a*b ≠ 0 := by
  rcases h with h | h
  · exact .inl (mul_ne_zero h h)
  · exact .inr (.inl (mul_ne_zero h h))

abbrev E (K : Type) [Field K] := {p : StrictTransform K // p.val.1 = (0,0,0)}

def V (a b : K) (h : a ≠ 0 ∨ b ≠ 0) : E K :=
  ⟨⟨((0,0,0),Quot.mk p2Rel ⟨(a*a,b*b,a*b),nz a b h⟩),
    ⟨_,rfl,by simp,by simp,by simp,by dsimp; ring⟩⟩,rfl⟩

def ver : P1 K → E K := by
  refine Quot.lift (fun u => V u.val.1 u.val.2 u.property) ?_
  rintro u v ⟨c,hc,h,i⟩
  refine Subtype.ext (Subtype.ext (Prod.ext rfl (Quot.sound
    ⟨c*c,mul_ne_zero hc hc,?_,?_,?_⟩)))
  all_goals simp only [h,i]
  all_goals ring

noncomputable def dir (e : E K) : P1 K :=
  readDir (fun t => Quot.mk p1Rel ⟨(1,t),Or.inl one_ne_zero⟩)
    (Quot.mk p1Rel ⟨(0,1),Or.inr one_ne_zero⟩) e.val.val.2

lemma invV (u : P1 K) : dir (ver u) = u := by
  induction u using Quot.inductionOn with
  | _ u =>
    obtain ⟨⟨a,b⟩,h⟩ := u
    change dir (V a b h) = _
    symm
    by_cases ha : a = 0
    · subst a
      simp [dir,V,readDir]
      exact Quot.sound ⟨b,h.resolve_left (by simp),by simp,by simp⟩
    · simp [dir,V,readDir,ha]
      exact Quot.sound ⟨a,ha,by simp,by dsimp; field_simp⟩

lemma surV (e : E K) : ver (dir e) = e := by
  obtain ⟨p,h⟩ := e
  rcases cover p with ⟨x,t,rfl⟩ | ⟨y,rfl⟩
  · have hx : x = 0 := congrArg Prod.fst h
    subst x
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · exact (ver _).property.trans h.symm
    · simp [dir,readDir,L,ver,V]
  · have hy : y = 0 := congrArg (fun w : K × K × K => w.2.1) h
    subst y
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · exact (ver _).property.trans h.symm
    · simp [dir,readDir,R,ver,V]

abbrev U (K : Type) [Field K] := {q : ConeA1 K // q ≠ coneOrigin K}

lemma nonzero (q : U K) :
    q.val.val.1 ≠ 0 ∨ q.val.val.2.1 ≠ 0 ∨ q.val.val.2.2 ≠ 0 := by
  by_contra! h
  exact q.property (Subtype.ext (Prod.ext h.1 (Prod.ext h.2.1 h.2.2)))

def liftC (q : U K) : StrictTransform K :=
  ⟨(q.val.val,Quot.mk p2Rel ⟨q.val.val,nonzero q⟩),
   ⟨_,rfl,mul_comm _ _,mul_comm _ _,mul_comm _ _,q.val.property⟩⟩

lemma uniq (p : StrictTransform K) (hp : p.val.1 ≠ (0,0,0))
    (q : U K) (h : q.val.val = p.val.1) : liftC q = p := by
  refine Subtype.ext (Prod.ext h ?_)
  rcases cover p with ⟨x,t,rfl⟩ | ⟨y,rfl⟩
  · have hx : x ≠ 0 := by intro e; apply hp; simp [L,e]
    refine Quot.sound ⟨x,hx,?_,?_,?_⟩
    all_goals simp [h,L,mul_assoc]
  · have hy : y ≠ 0 := by intro e; apply hp; simp [R,e]
    refine Quot.sound ⟨y,hy,?_,?_,?_⟩
    all_goals simp [h,R]

end OMA.Aux_mo_443768

open OMA.S_mo_443768 OMA.Aux_mo_443768

theorem OMA.solution : type_of% @OMA.S_mo_443768.main := by
  intro K inst
  refine ⟨?_,?_,⟨back,bundle,?_,invB,fun _ _ => rfl,fun _ _ => rfl,?_⟩,
    ⟨dir,ver,surV,invV,fun a b h => ⟨nz a b h,rfl⟩⟩,
    ⟨liftC,fun _ => rfl,uniq⟩,?_,?_⟩
  · rintro ⟨⟨x,y,z⟩,h⟩
    constructor
    · rintro ⟨hy,hx,_⟩
      change y = 0 at hy
      change x = 0 at hx
      subst x y
      simp at h
      exact Subtype.ext (Prod.ext rfl (Prod.ext rfl h))
    · intro e
      rw [e]
      simp [coneOrigin]
  · intro p
    rcases cover p with ⟨x,t,rfl⟩ | ⟨y,rfl⟩
    all_goals dsimp [L,R]; ring
  · intro p
    rcases cover p with ⟨x,t,rfl⟩ | ⟨y,rfl⟩
    · rw [backL]; rfl
    · rw [backR]; rfl
  · intro p
    have e : bundle (back p) = p := by
      rcases cover p with ⟨x,t,rfl⟩ | ⟨y,rfl⟩
      · rw [backL]; rfl
      · rw [backR]; rfl
    constructor
    · rintro (⟨t,h⟩ | ⟨s,h⟩)
      · rw [← e,h]
        change ((0:K),0*t*t,0*t) = _
        simp
      · rw [← e,h]
        change (0*s*s,(0:K),0*s) = _
        simp
    · intro h
      rcases cover p with ⟨x,t,rfl⟩ | ⟨y,rfl⟩
      · have hx : x = 0 := congrArg Prod.fst h
        subst x
        exact Or.inl ⟨t,backL _ _⟩
      · have hy : y = 0 := congrArg (fun w : K × K × K => w.2.1) h
        subst y
        exact Or.inr ⟨0,backR _⟩
  · intro t h
    field_simp
  · intro a b h
    refine ⟨nz a b h,fun l => ⟨_,rfl,?_,?_,?_,?_⟩⟩
    all_goals dsimp; ring
