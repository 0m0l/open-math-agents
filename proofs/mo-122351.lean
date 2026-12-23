import OMAStatements.S_mo_122351
import Mathlib

-- Problem: mo-122351
-- Upstream: https://mathoverflow.net/questions/122351
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_122351
open S_mo_122351
variable {G : GroupData} {I H : S_mo_122351.Subgroup G}

local instance grp (D : GroupData) : Group D.carrier where
  mul := D.mul
  one := D.one
  inv := D.inv
  mul_assoc := D.mul_assoc
  one_mul := D.one_mul
  mul_one := D.mul_one
  inv_mul_cancel := D.mul_left_inv

local instance az (D : AbGroupData) : Zero D.carrier := ⟨D.zero⟩
local instance aa (D : AbGroupData) : Add D.carrier := ⟨D.add⟩
local instance an (D : AbGroupData) : Neg D.carrier := ⟨D.neg⟩
local instance ab (D : AbGroupData) : AddCommGroup D.carrier where
  add := D.add
  zero := D.zero
  neg := D.neg
  add_assoc := D.add_assoc
  zero_add := D.zero_add
  add_zero := D.add_zero
  neg_add_cancel := D.add_left_neg
  add_comm := D.add_comm
  nsmul := nsmulRec
  zsmul := zsmulRec

lemma classify {ι : Type} [Fintype ι] (q : ι → ℕ)
    (f : ∀ i, G.carrier → Fin (q i)) (le : SubLe H I)
    (hf : ∀ x y, I.mem x → I.mem y → (H.mem (x⁻¹ * y) ↔ ∀ i, f i x = f i y)) :
    HasFiniteIndexIn I H := by
  classical
  let e := Fintype.equivFin (∀ i, Fin (q i))
  refine ⟨le, _, fun x => e (fun i => f i x), fun x y hx hy => ?_⟩
  rw [e.injective.eq_iff, funext_iff]
  exact hf x y hx hy

def conjG (a x : G.carrier) := a * x * a⁻¹

lemma core (ni : IsNormalIn G I) (fi : HasFiniteIndexIn I H)
    (cs : List G.carrier)
    (cover : ∀ g h, (∀ c ∈ cs, H.mem (conjG c h)) → H.mem (conjG g h)) :
    ∃ K : S_mo_122351.Subgroup G, SubLe K H ∧ IsNormalIn G K ∧ HasFiniteIndexIn I K := by
  classical
  let K : S_mo_122351.Subgroup G := {
    mem := fun x => ∀ g, H.mem (conjG g x)
    one_mem := by change ∀ g, H.mem (conjG g 1); simp [conjG]; exact H.one_mem
    mul_mem := by
      intro x y hx hy g
      change H.mem (conjG g (x * y))
      rw [show conjG g (x * y) = conjG g x * conjG g y by unfold conjG; group]
      exact H.mul_mem (hx g) (hy g)
    inv_mem := by
      intro x hx g
      change H.mem (conjG g x⁻¹)
      rw [show conjG g x⁻¹ = (conjG g x)⁻¹ by unfold conjG; group]
      exact H.inv_mem (hx g) }
  have le : SubLe K H := fun x hx => by simpa [conjG] using hx 1
  obtain ⟨hi,q,f,hf⟩ := fi
  refine ⟨K, le, ?_, ?_⟩
  · intro a x hx g
    change H.mem (conjG g (conjG a x))
    rw [show conjG g (conjG a x) = conjG (g*a) x by unfold conjG; group]
    exact hx _
  · let _ : Fintype {c // c ∈ cs} := (cs.finite_toSet).fintype
    apply classify (fun _ : {c // c ∈ cs} => q) (fun c x => f (conjG c.val x))
      (fun x hx => hi x (le x hx))
    intro x y hx hy
    have eq (c : G.carrier) : H.mem (conjG c (x⁻¹ * y)) ↔ f (conjG c x) = f (conjG c y) := by
      rw [show conjG c (x⁻¹ * y) = (conjG c x)⁻¹ * conjG c y by unfold conjG; group]
      exact hf _ _ (ni c x hx) (ni c y hy)
    exact ⟨fun h c => (eq _).mp (h c.val), fun h g =>
      cover g _ (fun c hc => (eq c).mpr (h ⟨c,hc⟩))⟩

variable (C : ConstructibleSheaf G I)

lemma transport {s t : C.pt} (p : s = t) (u : (C.stalk s).carrier) :
    HEq (Eq.rec (motive := fun s' _ => (C.stalk s').carrier) u p) u := by
  cases p
  rfl

lemma iaHE (h : G.carrier) (hi : I.mem h) (s : C.pt) (u : (C.stalk s).carrier) :
    HEq (inertiaAct C h hi s u) (C.act h s u) := transport C _ _

lemma actHE (g : G.carrier) {s t : C.pt} (p : s = t)
    {u : (C.stalk s).carrier} {v : (C.stalk t).carrier} (e : HEq u v) :
    HEq (C.act g s u) (C.act g t v) := by
  cases p
  rw [eq_of_heq e]

lemma mulHE (a b : G.carrier) (s : C.pt) (u : (C.stalk s).carrier) :
    HEq (C.act (a*b) s u) (C.act a (C.actPt b s) (C.act b s u)) :=
  (heq_of_eq (C.act_mul a b s u)).trans (transport C _ _)

lemma commute (g h k : G.carrier) (hh : I.mem h) (hk : I.mem k)
    (e : g*h = k*g) (s : C.pt) (u : (C.stalk s).carrier) :
    C.act g s (inertiaAct C h hh s u) =
      inertiaAct C k hk (C.actPt g s) (C.act g s u) := by
  apply eq_of_heq
  refine (actHE C g (C.actPt_inertia h hh s).symm (iaHE C h hh s u)).trans ?_
  refine (mulHE C g h s u).symm.trans ?_
  rw [e]
  exact (mulHE C k g s u).trans (iaHE C _ _ _ _).symm

def move {s t : C.pt} (p : s = t) : (C.stalk s).carrier →+ (C.stalk t).carrier where
  toFun u := Eq.rec (motive := fun s' _ => (C.stalk s').carrier) u p
  map_zero' := by cases p; rfl
  map_add' := by cases p; intros; rfl

def ia (h : G.carrier) (hi : I.mem h) (s : C.pt) :
    (C.stalk s).carrier →+ (C.stalk s).carrier :=
  (move C (C.actPt_inertia h hi s)).comp
    { toFun := C.act h s
      map_zero' := C.act_zero h s
      map_add' := C.act_add h s }

variable (le : SubLe H I)

lemma succ (s : C.pt) (n : ℕ) (u : (C.stalk s).carrier) :
    socleMem C H le s (n+1) u ↔ ∀ h (hh : H.mem h),
      socleMem C H le s n (ia C h (le h hh) s u + -u) := by
  rw [socleMem]
  rfl

def layer (norm : IsNormalIn G H) (n : ℕ) : Subsheaf C where
  mem s := socleMem C H le s n
  zero_mem := by
    intro s
    induction n with
    | zero => rfl
    | succ n ih =>
      apply (succ C le s n 0).mpr
      intro h hh
      rw [map_zero, neg_zero, add_zero]
      exact ih
  add_mem := by
    intro s u v hu hv
    induction n generalizing u v with
    | zero =>
      simp only [socleMem] at *
      rw [hu,hv,AbGroupData.zero_add]
    | succ n ih =>
      apply (succ C le s n (u+v)).mpr
      intro h hh
      rw [map_add, neg_add, add_add_add_comm]
      exact ih ((succ C le s n u).mp hu h hh) ((succ C le s n v).mp hv h hh)
  neg_mem := by
    intro s u hu
    induction n generalizing u with
    | zero =>
      change u = 0 at hu
      change -u = 0
      rw [hu, neg_zero]
    | succ n ih =>
      apply (succ C le s n (-u)).mpr
      intro h hh
      rw [map_neg, ← neg_add]
      exact ih ((succ C le s n u).mp hu h hh)
  act_mem := by
    intro g s u hu
    induction n generalizing u with
    | zero =>
      simp only [socleMem] at *
      rw [hu,C.act_zero]
    | succ n ih =>
      rw [socleMem] at hu ⊢
      intro k hk
      have hh : H.mem (g⁻¹ * k * g) := by
        have a : H.mem (g⁻¹ * k * (g⁻¹)⁻¹) := norm g⁻¹ k hk
        rwa [inv_inv] at a
      have a := ih (hu _ hh)
      rw [C.act_add, C.act_neg, commute C g _ k _ (le k hk) (by group)] at a
      exact a
  trans_mem := by
    intro e u hu
    induction n generalizing u with
    | zero =>
      simp only [socleMem] at *
      rw [hu,C.trans_zero]
    | succ n ih =>
      rw [socleMem] at hu ⊢
      intro h hh
      have a := ih (hu h hh)
      rw [C.trans_add, C.trans_neg] at a
      unfold inertiaAct at *
      rw [C.trans_inertia e h (le h hh)] at a
      exact a

lemma upward (norm : IsNormalIn G H) (s : C.pt) (n : ℕ) (u : (C.stalk s).carrier)
    (hu : socleMem C H le s n u) : socleMem C H le s (n+1) u := by
  induction n generalizing u with
  | zero =>
    rw [socleMem] at hu
    rw [hu]
    exact (layer C le norm 1).zero_mem s
  | succ n ih =>
    rw [socleMem] at hu ⊢
    exact fun h hh => ih _ (hu h hh)

lemma stable (F : Subsheaf C) (x : G.carrier) (hx : I.mem x)
    (s : C.pt) (u : (C.stalk s).carrier) (hu : F.mem s u) :
    F.mem s (ia C x hx s u) := by
  have tr {t : C.pt} (p : t = s) (v : (C.stalk t).carrier) (hv : F.mem t v) :
      F.mem s (move C p v) := by cases p; exact hv
  exact tr (C.actPt_inertia x hx s) _ (F.act_mem x s hu)

lemma compose (x h y : G.carrier) (hx : I.mem x) (hh : I.mem h) (hy : I.mem y)
    (eq : x*h = y) (s : C.pt) (u : (C.stalk s).carrier) :
    ia C x hx s (ia C h hh s u) = ia C y hy s u := by
  subst y
  apply eq_of_heq
  exact (iaHE C x hx s _).trans
    ((actHE C x (C.actPt_inertia h hh s).symm (iaHE C h hh s u)).trans
      ((mulHE C x h s u).symm.trans (iaHE C _ hy s u).symm))

def filt (norm : IsNormalIn G H) (N : ℕ)
    (top : ∀ s u, socleMem C H le s N u) (q : ℕ) (f : G.carrier → Fin q)
    (hf : ∀ x y, I.mem x → I.mem y → (H.mem (x⁻¹ * y) ↔ f x = f y)) :
    FiniteQuotientFiltration C where
  len := N
  step i := layer C le norm i.val
  bot := fun _ _ => Iff.rfl
  top := top
  mono i s u := upward C le norm s i.val u
  quotSize := q
  quotMap := f
  inertia_factors := by
    intro i s u hu x y hx hy eq
    have hh := (hf x y hx hy).mpr eq
    have a := (succ C le s i.val u).mp hu _ hh
    have b := stable C (layer C le norm i.val) x hx s _ a
    rw [map_add, map_neg, compose C x _ y hx _ hy (by group)] at b
    exact b

lemma restrictSocle {K : S_mo_122351.Subgroup G} (lk : SubLe K I) (kh : SubLe K H)
    (s : C.pt) (n : ℕ) (u : (C.stalk s).carrier) (hu : socleMem C H le s n u) :
    socleMem C K lk s n u := by
  induction n generalizing u with
  | zero => exact hu
  | succ n ih =>
    rw [socleMem] at hu ⊢
    exact fun h hh => ih _ (hu h (kh h hh))

lemma existsFilt (ni : IsNormalIn G I) (hyp : StratumwiseQuasiUnipotent C) :
    Nonempty (FiniteQuotientFiltration C) := by
  classical
  unfold StratumwiseQuasiUnipotent at hyp
  choose R L d norm fi top using hyp
  let K : S_mo_122351.Subgroup G := {
    mem := fun x => I.mem x ∧ ∀ r, (R r).mem x
    one_mem := ⟨I.one_mem,fun r => (R r).one_mem⟩
    mul_mem := fun a b => ⟨I.mul_mem a.1 b.1,fun r => (R r).mul_mem (a.2 r) (b.2 r)⟩
    inv_mem := fun a => ⟨I.inv_mem a.1,fun r => (R r).inv_mem (a.2 r)⟩ }
  have lk : SubLe K I := fun _ hx => hx.1
  have nk : IsNormalIn G K := fun g x hx =>
    ⟨ni g x hx.1,fun r => norm r g x (hx.2 r)⟩
  choose q f hf using fun r => (fi r).2
  have fk : HasFiniteIndexIn I K := by
    apply classify q f lk
    intro x y hx hy
    exact ⟨fun h r => (hf r x y hx hy).mp (h.2 r),fun h =>
      ⟨I.mul_mem (I.inv_mem hx) hy, fun r => (hf r x y hx hy).mpr (h r)⟩⟩
  obtain ⟨_,m,p,hp⟩ := fk
  refine ⟨filt C lk nk (Finset.univ.sup d) ?_ m p hp⟩
  intro s u
  have h := restrictSocle C (L (C.stratum s)) lk (fun _ hx => hx.2 _) s _ u
    (top _ s rfl u)
  have bd : d (C.stratum s) ≤ Finset.univ.sup d := Finset.le_sup (Finset.mem_univ _)
  exact Nat.le_induction h (fun n _ a => upward C lk nk s n u a) _ bd

def ker : S_mo_122351.Subgroup zTimesZ2 where
  mem x := x.2 = false
  one_mem := rfl
  mul_mem := by
    intro x y hx hy
    change xor x.2 y.2 = false
    rw [hx,hy]
    rfl
  inv_mem := fun h => h

lemma kl : SubLe ker (fullSubgroup zTimesZ2) := fun _ _ => trivial

lemma kn : IsNormalIn zTimesZ2 ker := by
  intro g h hh
  change h.2 = false at hh
  change xor (xor g.2 h.2) g.2 = false
  rw [hh]
  cases g.2 <;> rfl

def parity (x : zTimesZ2.carrier) : Fin 2 := if x.2 then 1 else 0

lemma kp (x y : zTimesZ2.carrier) (_ : (fullSubgroup zTimesZ2).mem x)
    (_ : (fullSubgroup zTimesZ2).mem y) :
    ker.mem (x⁻¹ * y) ↔ parity x = parity y := by
  change xor x.2 y.2 = false ↔ _
  unfold parity
  cases x.2 <;> cases y.2 <;> decide

lemma kt (s : witnessSheaf.pt) (u : (witnessSheaf.stalk s).carrier) :
    socleMem witnessSheaf ker kl s 2 u := by
  rw [socleMem]
  intro h hh
  rw [socleMem]
  intro k hk
  rw [socleMem]
  change h.2 = false at hh
  change k.2 = false at hk
  cases s with
  | false =>
    let v : ℤ × ℤ := u
    let a := boolSign h.2 (v.1 + h.1 * v.2) + -v.1
    let b := boolSign h.2 v.2 + -v.2
    change (boolSign k.2 (a + k.1 * b) + -a, boolSign k.2 b + -b) = ((0,0) : ℤ × ℤ)
    simp [b,hh,hk,boolSign]
  | true =>
    let v : ℤ := u
    let a := boolSign h.2 v + -v
    change boolSign k.2 a + -a = (0 : ℤ)
    simp [hk,boolSign]

lemma infiniteAct : ¬ ∃ (q : Nat) (f : zTimesZ2.carrier → Fin q),
    ∀ x y, f x = f y →
      ∀ u : (witnessSheaf.stalk false).carrier,
        witnessSheaf.act x false u = witnessSheaf.act y false u := by
  rintro ⟨q,f,h⟩
  have inj : Function.Injective (fun n : ℤ => f (n,false)) := by
    intro x y e
    have a := h (x,false) (y,false) e ((0,1) : ℤ × ℤ)
    change ((0 + x * 1,1) : ℤ × ℤ) = (0 + y * 1,1) at a
    simpa using a
  let _ : Finite ℤ := Finite.of_injective _ inj
  exact not_finite ℤ

lemma mid : socleMem witnessSheaf ker kl false 1 ((1,0) : ℤ × ℤ) := by
  intro h hh
  change h.2 = false at hh
  change (boolSign h.2 (1 + h.1 * 0) + -1, boolSign h.2 0 + -0) = ((0,0) : ℤ × ℤ)
  simp [hh,boolSign]

lemma outside : ¬ socleMem witnessSheaf ker kl false 1 ((0,1) : ℤ × ℤ) := by
  intro h
  have a := h ((1,false) : ℤ × Bool) rfl
  change ((1,0) : ℤ × ℤ) = (0,0) at a
  contradiction

end OMA.Aux_mo_122351

open OMA.Aux_mo_122351 OMA.S_mo_122351

theorem OMA.solution : type_of% @OMA.S_mo_122351.main := by
  refine ⟨fun _ _ ni C h => existsFilt C ni h, fun _ _ _ ni fi cs h => core ni fi cs h,
    ?_, infiniteAct, ?_⟩
  · intro r
    exact ⟨ker,kl,2,kn,⟨kl,2,parity,kp⟩,fun s _ => kt s⟩
  · refine ⟨filt witnessSheaf kl kn 2 kt 2 parity kp,rfl,?_,?_⟩
    · exact ⟨((1,0) : ℤ × ℤ),mid,by change ((1,0) : ℤ × ℤ) ≠ (0,0); decide⟩
    · exact ⟨((0,1) : ℤ × ℤ),outside⟩
