import OMAStatements.S_mo_244709
import Mathlib

-- Problem: mo-244709
-- Upstream: https://mathoverflow.net/questions/244709
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_244709
namespace OMA.Aux_mo_244709
variable {A B C D : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D]

omit [CommRing A] in
lemma we {x y : Witt2 A} (h : x.c0 = y.c0) (k : x.c1 = y.c1) : x = y :=
  congrArg₂ Witt2.mk h k

lemma ae {s : CRingHom A B} {t : CRingHom A C} {f g : OMA.S_mo_244709.AlgHom s t}
    (h : ∀ b, f.hom.toFun b = g.hom.toFun b) : f = g := by
  cases f with | mk f _ => cases g with | mk g _ =>
    cases f; cases g; congr 2; exact funext h

lemma wa {s : CRingHom A B} {t : Witt2Hom A C} {f g : Witt2AlgHom s t}
    (h : ∀ b, f.hom.toFun b = g.hom.toFun b) : f = g := by
  cases f with | mk f _ => cases g with | mk g _ =>
    cases f; cases g; congr 2; exact funext h

variable (s : CRingHom A B)
lemma mz : s.toFun 0 = 0 := by
  simpa using (s.map_add 0 0)
lemma ms (a b : A) : s.toFun (a - b) = s.toFun a - s.toFun b := by
  rw [eq_sub_iff_add_eq, ← s.map_add, sub_add_cancel]
lemma mt : s.toFun 2 = 2 := by rw [← one_add_one_eq_two, s.map_add, s.map_one, one_add_one_eq_two]
lemma mo : witt2Map s (witt2One A) = witt2One B := by
  simp [witt2Map, witt2One, s.map_one, mz]
lemma ma (x y : Witt2 A) :
    witt2Map s (witt2Add x y) = witt2Add (witt2Map s x) (witt2Map s y) := by
  simp [witt2Map, witt2Add, ms, s.map_add, s.map_mul]
lemma mm (x y : Witt2 A) :
    witt2Map s (witt2Mul x y) = witt2Mul (witt2Map s x) (witt2Map s y) := by
  simp [witt2Map, witt2Mul, mt, s.map_add, s.map_mul]

def mix (e x y : A) := e*x + (1-e)*y
lemma mixSame (e x : A) : mix e x x = x := by unfold mix; ring
lemma mixAdd (e x y z w : A) :
    mix e (x+y) (z+w) = mix e x z + mix e y w := by unfold mix; ring
lemma mixMul {e : A} (he : e*e=e) (x y z w : A) :
    mix e (x*y) (z*w) = mix e x z * mix e y w := by
  unfold mix
  linear_combination -(x-z)*(y-w)*he

variable {α : Witt2Hom A C} {t : CRingHom A D} (r : SqZeroReduction α t)
include r in
lemma liftE (a : D) (ha : a*a=a) : ∃ e : C, r.q.toFun e = a ∧ e*e=e := by
  obtain ⟨x,hx⟩ := r.q_surj a
  have h : r.q.toFun (x*x-x) = 0 := by rw [ms, r.q.map_mul, hx, ha, sub_self]
  refine ⟨x-(x+x-1)*(x*x-x), ?_, ?_⟩
  · rw [ms, r.q.map_mul, h, mul_zero, sub_zero, hx]
  · linear_combination (4*x^2-4*x-3) * r.sq_zero _ _ h h
lemma uniqE (x y : C) (hx : x*x=x) (hy : y*y=y) (h : r.q.toFun x = r.q.toFun y) :
    x = y := by
  have k : r.q.toFun (x-y) = 0 := by rw [ms,h,sub_self]
  have z := r.sq_zero _ _ k k
  apply sub_eq_zero.mp
  linear_combination (x-y)*z + (3*y-x-1)*hx + (y-3*x+1)*hy

def p : CRingHom (Prod2 A) A := ⟨Prod2.fst,rfl,fun _ _ => rfl,fun _ _ => rfl⟩
def q : CRingHom (Prod2 A) A := ⟨Prod2.snd,rfl,fun _ _ => rfl,fun _ _ => rfl⟩
def E (A : Type) [CommRing A] : Prod2 A := ⟨1,0⟩
def W (A : Type) [CommRing A] : Witt2 (Prod2 A) := ⟨E A,0⟩
lemma pairEq {x y : Witt2 (Prod2 A)} (h : witt2Map p x = witt2Map p y)
    (k : witt2Map q x = witt2Map q y) : x = y := by
  exact we (congrArg₂ Prod2.mk (congrArg Witt2.c0 h) (congrArg Witt2.c0 k))
    (congrArg₂ Prod2.mk (congrArg Witt2.c1 h) (congrArg Witt2.c1 k))

lemma splitEt (A : Type) [CommRing A] : IsWitt2FormallyEtale (prod2Diag A) := by
  intro C D _ _ α t r ψ
  have ee : E A * E A = E A :=
    congrArg₂ Prod2.mk (one_mul (1:A)) (zero_mul (0:A))
  obtain ⟨e,he,ei⟩ := liftE r (ψ.hom.toFun (E A)) (by rw [← ψ.hom.map_mul,ee])
  constructor
  · let f : Witt2Hom (Prod2 A) C := {
      toFun := fun x => mix e (α.toFun (witt2Map p x)) (α.toFun (witt2Map q x))
      map_one := by rw [mo,mo,α.map_one,mixSame]
      map_add := by intros; rw [ma,ma,α.map_add,α.map_add,mixAdd]
      map_mul := by intros; rw [mm,mm,α.map_mul,α.map_mul,mixMul ei] }
    refine ⟨⟨f, fun x => mixSame e (α.toFun x)⟩, ?_⟩
    intro x
    change r.q.toFun (mix e (α.toFun (witt2Map p x)) (α.toFun (witt2Map q x))) = _
    unfold mix
    rw [r.q.map_add,r.q.map_mul,r.q.map_mul,ms,r.q.map_one,he,r.q_compat,r.q_compat,
      ← ψ.commutes,← ψ.commutes,sub_mul,one_mul]
    apply (add_sub_assoc _ _ _).symm.trans
    rw [sub_eq_iff_eq_add,← ψ.hom.map_mul,← ψ.hom.map_mul,← ψ.hom.map_add,← ψ.hom.map_add]
    apply congrArg ψ.hom.toFun
    change Prod2.mk (1*x.c0.fst+x.c0.snd) (0*x.c0.fst+x.c0.snd) =
      Prod2.mk (x.c0.fst+1*x.c0.snd) (x.c0.snd+0*x.c0.snd)
    simp
  · intro f g hf hg
    have wi : witt2Mul (W A) (W A) = W A := by
      exact we ee (by simp [W,witt2Mul])
    have eq := uniqE r (f.hom.toFun (W A)) (g.hom.toFun (W A))
      (by rw [← f.hom.map_mul,wi]) (by rw [← g.hom.map_mul,wi]) (by rw [hf,hg])
    apply wa
    intro x
    let d := witt2Map (prod2Diag A)
    have iden : witt2Add x (witt2Mul (W A) (d (witt2Map q x))) =
        witt2Add (witt2Mul (W A) (d (witt2Map p x))) (d (witt2Map q x)) := by
      apply pairEq
      · rw [ma,ma,mm,mm]
        change witt2Add (witt2Map p x) (witt2Mul (witt2One A) (witt2Map q x)) =
          witt2Add (witt2Mul (witt2One A) (witt2Map p x)) (witt2Map q x)
        simp [witt2Mul,witt2One,witt2Map]
      · rw [ma,ma,mm,mm]
        change witt2Add (witt2Map q x) (witt2Mul (witt2Zero A) (witt2Map q x)) =
          witt2Add (witt2Mul (witt2Zero A) (witt2Map p x)) (witt2Map q x)
        simp [witt2Mul,witt2Zero,witt2Map,witt2Add]
    have a := congrArg f.hom.toFun iden
    have b := congrArg g.hom.toFun iden
    simp only [d,f.hom.map_add,g.hom.map_add,f.hom.map_mul,g.hom.map_mul,
      f.commutes,g.commutes,eq] at a b
    exact add_right_cancel (a.trans b.symm)

lemma ga (x y : Witt2 A) :
    witt2Ghost1 (witt2Add x y) = witt2Ghost1 x + witt2Ghost1 y := by
  unfold witt2Ghost1 witt2Add; dsimp; ring
lemma gm (x y : Witt2 A) :
    witt2Ghost1 (witt2Mul x y) = witt2Ghost1 x * witt2Ghost1 y := by
  unfold witt2Ghost1 witt2Mul; dsimp; ring
lemma go : witt2Ghost1 (witt2One A) = 1 := by simp [witt2Ghost1,witt2One]
lemma gn (x : Witt2 A) : witt2Ghost1 (witt2Map s x) = s.toFun (witt2Ghost1 x) := by
  simp [witt2Ghost1,witt2Map,s.map_add,s.map_mul,mt]
variable {u : A} (hu : 2*u=1)
include hu
lemma invL (x : Witt2 A) : witt2GhostInv u x.c0 (witt2Ghost1 x) = x := by
  refine we rfl ?_
  change u * (x.c0*x.c0+2*x.c1-x.c0*x.c0) = x.c1
  rw [add_sub_cancel_left,← mul_assoc,mul_comm u,hu,one_mul]
lemma invR (x y : A) : witt2Ghost1 (witt2GhostInv u x y) = y := by
  change x*x+2*(u*(y-x*x))=y
  rw [← mul_assoc,hu,one_mul,add_sub_cancel]
lemma geq {x y : Witt2 A} (a : x.c0=y.c0) (b : witt2Ghost1 x=witt2Ghost1 y) : x=y :=
  (invL hu x).symm.trans ((congrArg₂ (witt2GhostInv u) a b).trans (invL hu y))
lemma gd (x : A) : witt2Ghost1 (witt2Diag u x) = x := invR hu x x
lemma g0 : witt2Ghost1 (witt2Idem0 u) = 0 := by
  simp [witt2Ghost1,witt2Idem0,hu]
lemma g1 : witt2Ghost1 (witt2Idem1 u) = 1 := by
  simp [witt2Ghost1,witt2Idem1,hu]
lemma mapped : 2*s.toFun u=1 := by rw [← mt s,← s.map_mul,hu,s.map_one]

def diag (h : 2*u=1) (f : Witt2Hom A C) : CRingHom A C where
  toFun x := f.toFun (witt2Diag u x)
  map_one := by rw [← f.map_one]; exact congrArg f.toFun (geq h rfl (by rw [gd h,go]))
  map_add x y := by
    rw [← f.map_add]; exact congrArg f.toFun (geq h rfl (by rw [ga,gd h,gd h,gd h]))
  map_mul x y := by
    rw [← f.map_mul]; exact congrArg f.toFun (geq h rfl (by rw [gm,gd h,gd h,gd h]))

lemma idem (f : Witt2Hom A C) :
    f.toFun (witt2Idem0 u) * f.toFun (witt2Idem0 u) = f.toFun (witt2Idem0 u) := by
  rw [← f.map_mul]
  exact congrArg f.toFun (geq hu (one_mul _) (by rw [gm,g0 hu,zero_mul]))
lemma compE (f : Witt2Hom A C) :
    1-f.toFun (witt2Idem0 u) = f.toFun (witt2Idem1 u) := by
  rw [sub_eq_iff_eq_add,← f.map_add,← f.map_one]
  exact congrArg f.toFun (geq hu (zero_add _).symm (by rw [ga,go,g0 hu,g1 hu,add_zero]))
lemma decomp (x : Witt2 B) :
    witt2Add (witt2Mul (witt2Map s (witt2Idem0 u)) (witt2Diag (s.toFun u) x.c0))
      (witt2Mul (witt2Map s (witt2Idem1 u)) (witt2Diag (s.toFun u) (witt2Ghost1 x))) = x := by
  apply geq (mapped s hu)
  · change s.toFun 1*x.c0+s.toFun 0*witt2Ghost1 x=x.c0
    rw [s.map_one,mz,one_mul,zero_mul,add_zero]
  · rw [ga,gm,gm,gn,gn,g0 hu,g1 hu,mz,s.map_one,zero_mul,one_mul,zero_add,gd (mapped s hu)]
end OMA.Aux_mo_244709

open OMA.Aux_mo_244709
theorem OMA.solution : type_of% @OMA.S_mo_244709.main := by
  refine ⟨?_,?_,?_⟩
  · intro A _
    refine ⟨?_, fun _ _ f => ⟨mo f, ma f, mm f⟩, fun x y => ⟨rfl,rfl,ga x y,gm x y⟩,?_,?_⟩
    · unfold IsWitt2CommRing
      repeat' constructor
      all_goals
        intros
        apply we <;> dsimp [witt2Add,witt2Mul,witt2Neg,witt2Zero,witt2One] <;> ring
    · intro x
      exact ⟨fun h => ⟨x.c1,we h.symm rfl⟩,by rintro ⟨a,rfl⟩; rfl⟩
    · intro h a b
      simp [witt2Mul,witt2Versch,witt2Zero,h]
  · intro A _ _
    refine ⟨splitEt A,?_⟩
    intro B C D _ _ _ s α t r et kill
    let F := fun (f : Witt2AlgHom s α) (b : B) => r.q.toFun (f.hom.toFun ⟨b,0⟩)
    have red (f : Witt2AlgHom s α) (x : Witt2 B) :
        r.q.toFun (f.hom.toFun x) = F f x.c0 := by
      have h : x = witt2Add ⟨x.c0,0⟩ (witt2Versch x.c1) := by
        apply we <;> simp [witt2Add,witt2Versch]
      conv => lhs; rw [h,f.hom.map_add,r.q.map_add,kill,add_zero]
    let R : Witt2AlgHom s α → OMA.S_mo_244709.AlgHom s t := fun f => {
      hom := {
        toFun := F f
        map_one := by change r.q.toFun (f.hom.toFun (witt2One B)) = 1; rw [f.hom.map_one,r.q.map_one]
        map_add := by
          intro x y
          have h := red f (witt2Add ⟨x,0⟩ ⟨y,0⟩)
          rw [f.hom.map_add,r.q.map_add] at h
          exact h.symm
        map_mul := by
          intro x y
          have h := red f (witt2Mul ⟨x,0⟩ ⟨y,0⟩)
          rw [f.hom.map_mul,r.q.map_mul] at h
          exact h.symm }
      commutes := by
        intro a
        have h := red f (witt2Map s ⟨a,0⟩)
        rw [f.commutes,r.q_compat] at h
        exact h.symm }
    refine ⟨R, fun _ _ => rfl, ?_, ?_⟩
    · intro ψ
      obtain ⟨f,h⟩ := (et C D α t r ψ).1
      exact ⟨f, ae (fun b => h ⟨b,0⟩)⟩
    · intro f g h
      apply (et C D α t r (R g)).2 f g
      · rw [← h]; exact red f
      · exact red g
  · intro A _ u hu
    refine ⟨invL hu, fun x y => ⟨rfl,invR hu x y⟩,?_⟩
    intro B C _ _ s α
    let T : Witt2AlgHom s α → OMA.S_mo_244709.AlgHom s (diag hu α) := fun f =>
      ⟨diag (mapped s hu) f.hom, by
        intro a
        have h := f.commutes (witt2Diag u a)
        simp only [witt2Map,witt2Diag,s.map_mul,ms] at h
        exact h⟩
    let e := α.toFun (witt2Idem0 u)
    let U : OMA.S_mo_244709.AlgHom s (diag hu α) → Witt2AlgHom s α := fun ψ => {
      hom := {
        toFun := fun x => mix e (ψ.hom.toFun x.c0) (ψ.hom.toFun (witt2Ghost1 x))
        map_one := by rw [go]; change mix e (ψ.hom.toFun 1) _ = _; rw [ψ.hom.map_one,mixSame]
        map_add := by
          intro x y
          rw [ga]
          simp only [witt2Add,ψ.hom.map_add,mixAdd]
        map_mul := by
          intro x y
          rw [gm]
          simp only [witt2Mul,ψ.hom.map_mul]
          exact mixMul (idem hu α) _ _ _ _ }
      commutes := by
        intro x
        dsimp only
        rw [gn]
        change mix e (ψ.hom.toFun (s.toFun x.c0)) _ = _
        rw [ψ.commutes,ψ.commutes]
        unfold mix e
        rw [compE hu]
        have h := congrArg α.toFun (decomp (⟨id,rfl,fun _ _ => rfl,fun _ _ => rfl⟩ : CRingHom A A) hu x)
        rw [α.map_add,α.map_mul,α.map_mul] at h
        exact h }
    refine ⟨diag hu α,T,U,fun _ => rfl,fun _ _ => rfl,?_,?_,?_⟩
    · intro ψ x
      simp only [U,mix,e,compE hu,witt2Trunc]
    · intro f
      apply wa
      intro x
      have h := congrArg f.hom.toFun (decomp s hu x)
      rw [f.hom.map_add,f.hom.map_mul,f.hom.map_mul,f.commutes,f.commutes,← compE hu] at h
      exact h
    · intro ψ
      apply ae
      intro b
      change mix e (ψ.hom.toFun b) (ψ.hom.toFun (witt2Ghost1 (witt2Diag (s.toFun u) b))) = _
      rw [gd (mapped s hu),mixSame]
