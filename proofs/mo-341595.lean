import OMAStatements.S_mo_341595

open OMA.S_mo_341595

namespace OMA.P_mo_341595

lemma pow_map {A B : CommRingData} (f : RingHomData A B) (a : A.car) (n : Nat) :
    f.fn (ringPow A a n) = ringPow B (f.fn a) n := by
  induction n with
  | zero => exact f.map_one
  | succ n ih =>
    change f.fn (A.mul a (ringPow A a n)) = B.mul (f.fn a) (ringPow B (f.fn a) n)
    rw [f.map_mul, ih]

lemma pow_zero (K : DomainData) (a : K.car) (n : Nat)
    (h : ringPow K.toCommRingData a n = K.zero) : a = K.zero := by
  induction n with
  | zero => exact False.elim (K.one_ne_zero h)
  | succ n ih =>
    change K.mul a (ringPow K.toCommRingData a n) = K.zero at h
    exact (K.mul_eq_zero _ _ h).elim id ih

lemma nil_zero {A : CommRingData} {K : DomainData}
    (f : RingHomData A K.toCommRingData) (a : A.car) (h : IsNilpotent A a) :
    f.fn a = K.zero := by
  obtain ⟨n, hn⟩ := h
  apply pow_zero K _ n
  rw [← pow_map f a n, hn, f.map_zero]

lemma respects {A : CommRingData} {K : DomainData}
    (f : RingHomData A K.toCommRingData) (a b : A.car) (h : NilRel A a b) :
    f.fn a = f.fn b := by
  have h1 := nil_zero f (A.add a (A.neg b)) h
  rw [f.map_add] at h1
  have h2 := f.map_add (A.neg b) b
  rw [A.add_left_neg, f.map_zero] at h2
  calc
    f.fn a = K.add (f.fn a) K.zero := (K.add_zero _).symm
    _ = K.add (f.fn a) (K.add (f.fn (A.neg b)) (f.fn b)) := by rw [← h2]
    _ = K.add (K.add (f.fn a) (f.fn (A.neg b))) (f.fn b) :=
      (K.add_assoc _ _ _).symm
    _ = f.fn b := by rw [h1, K.zero_add]

lemma sub_zero (G : AbGrp) (x y : G.car) (h : G.add x (G.neg y) = G.zero) :
    x = y := by
  calc
    x = G.add x G.zero := (G.add_zero _).symm
    _ = G.add x (G.add (G.neg y) y) := by rw [G.add_left_neg]
    _ = G.add (G.add x (G.neg y)) y := (G.add_assoc _ _ _).symm
    _ = y := by rw [h, G.zero_add]

def zeroHom (G H : AbGrp) : AbHom G H where
  fn := fun _ => H.zero
  map_zero := rfl
  map_add := fun _ _ => (H.zero_add _).symm

def identityHom (G : AbGrp) : AbHom G G where
  fn := id
  map_zero := rfl
  map_add := fun _ _ => rfl

def two : AbGrp where
  car := Bool
  zero := false
  add := Bool.xor
  neg := id
  add_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  zero_add := by intro a; cases a <;> rfl
  add_zero := by intro a; cases a <;> rfl
  add_comm := by intro a b; cases a <;> cases b <;> rfl
  add_left_neg := by intro a; cases a <;> rfl

def chain : ZChain where
  obj := fun _ => two
  d := fun _ => zeroHom two two

def htpy : ZChainSelfHtpy chain chain where
  s := fun _ => identityHom two
  zero_htpy := by intros; rfl

def group : Groupoid where
  Obj := Unit
  Hom := fun _ _ => Bool
  id := fun _ => false
  comp := Bool.xor
  inv := id
  id_comp := by intros X Y f; cases f <;> rfl
  comp_id := by intros X Y f; cases f <;> rfl
  hom_inv := by intros X Y f; cases f <;> rfl
  inv_hom := by intros X Y f; cases f <;> rfl

end OMA.P_mo_341595

open OMA.P_mo_341595

theorem OMA.solution : type_of% @OMA.S_mo_341595.main := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro D T X n i
    let e := D.adj_equiv T X
    constructor
    · intro x y h
      have h' := congrArg (e.toFun (n + 1)) h
      rw [e.comm_deg, e.comm_deg] at h'
      change e.toFun n x = e.toFun n y at h'
      have hh := congrArg (e.invFun n) h'
      simpa only [e.left_inv] using hh
    · intro y
      refine ⟨e.invFun n (e.toFun (n + 1) y), ?_⟩
      have hh := e.comm_deg n i (e.invFun n (e.toFun (n + 1) y))
      change e.toFun (n + 1) _ = e.toFun n _ at hh
      have he := e.right_inv n (e.toFun (n + 1) y)
      have heq : e.toFun (n + 1) (D.Map (D.incl T) X |>.deg n i (e.invFun n (e.toFun (n + 1) y))) = e.toFun (n + 1) y := hh.trans he
      have h' := congrArg (e.invFun (n + 1)) heq
      simpa only [e.left_inv] using h'
  · intro A K f
    refine ⟨nil_zero f, ?_⟩
    let q : RedQuot A → K.car := Quot.lift f.fn (respects f)
    refine ⟨q, fun _ => rfl, ?_⟩
    intro q' h
    funext x
    induction x using Quot.ind with
    | _ a => exact h a
  · intro A K h f g hh n x
    cases n with
    | zero =>
      obtain ⟨s⟩ := hh
      apply sub_zero (K.obj 0)
      rw [s.htpy0, h 0 ((s.s 0).fn x), (K.d 0).map_zero]
    | succ n => rw [h n ((f.level (n + 1)).fn x), h n ((g.level (n + 1)).fn x)]
  · intro A K h f hf
    let l : ∀ n, AbHom (A.obj n) (K.obj n)
      | 0 => f
      | n + 1 => zeroHom (A.obj (n + 1)) (K.obj (n + 1))
    let F : ConnChainMap A K := {
      level := l
      comm := by
        intro n x
        cases n with
        | zero => exact (hf x).trans (K.d 0).map_zero.symm
        | succ n => exact (K.d (n + 1)).map_zero.symm }
    refine ⟨F, fun _ => rfl, ?_⟩
    intro g hg n x
    cases n with
    | zero => exact hg x
    | succ n => exact h n ((g.level (n + 1)).fn x)
  · exact ⟨chain, chain, htpy, true, by change true ≠ false; decide⟩
  · exact ⟨group, (), true, fun x => by cases x; rfl, by change true ≠ false; decide⟩
