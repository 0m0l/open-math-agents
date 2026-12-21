import OMAStatements.S_mo_417721
import Mathlib

-- Problem: mo-417721
-- Upstream: https://mathoverflow.net/questions/417721
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_417721
namespace OMA.Aux_mo_417721

instance (A : AbGrp) : Zero A.Carrier := ⟨A.zero⟩
instance (A : AbGrp) : Add A.Carrier := ⟨A.add⟩
instance (A : AbGrp) : Neg A.Carrier := ⟨A.neg⟩
instance grp (A : AbGrp) : AddCommGroup A.Carrier where
  add := A.add
  zero := A.zero
  neg := A.neg
  add_assoc := A.add_assoc
  add_comm := A.add_comm
  zero_add := A.zero_add
  add_zero a := (A.add_comm _ _).trans (A.zero_add a)
  neg_add_cancel := A.add_left_neg
  nsmul := nsmulRec
  zsmul := zsmulRec

variable {A B C G : AbGrp} {X : Type} [DecidableEq X]

def hom (f : AbHom A B) : A.Carrier →+ B.Carrier :=
  AddMonoidHom.mk' f.toFun f.map_add

def pack (f : A.Carrier →+ B.Carrier) : AbHom A B := ⟨f, f.map_add⟩

def gen (x : X) : (freeAbGrp X).Carrier := Quot.mk FreeAbRel [(x,1)]

def total (f : X → G.Carrier) (l : List (X × ℤ)) :=
  (l.map fun p => p.2 • f p.1).sum

lemma totalSum (f : X → G.Carrier) (l : List (X × ℤ)) (s : Finset X)
    (h : ∀ p ∈ l, p.1 ∈ s) :
    total f l = ∑ x ∈ s, evalList l x • f x := by
  induction l with
  | nil => simp [total, evalList]
  | cons p l ih =>
    have hp := h p (by simp)
    change p.2 • f p.1 + total f l = _
    rw [ih (fun q hq => h q (by simp [hq]))]
    simp [evalList, add_smul, Finset.sum_add_distrib, ite_smul, hp]

def liftF (f : X → G.Carrier) : (freeAbGrp X).Carrier →+ G.Carrier :=
  AddMonoidHom.mk' (Quot.lift (total f) (by
    intro l k h
    let s := (l.map Prod.fst ++ k.map Prod.fst).toFinset
    rw [totalSum f l s (by intro p hp; simp [s]; left; exact ⟨p.2,hp⟩),
        totalSum f k s (by intro p hp; simp [s]; right; exact ⟨p.2,hp⟩), funext h])) (by
    intro a b
    induction a using Quot.ind with | _ l =>
    induction b using Quot.ind with | _ k =>
    change total f (l ++ k) = total f l + total f k
    simp [total])

lemma onGen (f : X → G.Carrier) (x : X) : liftF f (gen x) = f x := by
  change total f [(x,1)] = _
  simp [total]

lemma freeExt (f g : (freeAbGrp X).Carrier →+ G.Carrier)
    (h : ∀ x, f (gen x) = g (gen x)) (d : (freeAbGrp X).Carrier) : f d = g d := by
  induction d using Quot.ind with | _ l =>
  induction l with
  | nil => exact f.map_zero.trans g.map_zero.symm
  | cons p l ih =>
    let u : ℤ →+ (freeAbGrp X).Carrier := AddMonoidHom.mk'
      (fun n => Quot.mk FreeAbRel [(p.1,n)]) (by
        intro a b
        apply Quot.sound
        intro x
        change evalList [(p.1,a+b)] x = evalList [(p.1,a),(p.1,b)] x
        simp [evalList] ; split <;> simp)
    let t : (freeAbGrp X).Carrier := Quot.mk FreeAbRel l
    change f (u p.2 + t) = g (u p.2 + t)
    have hu : u p.2 = p.2 • gen p.1 := by
      change _ = p.2 • u 1
      rw [← map_zsmul, smul_eq_mul, mul_one]
    rw [hu, map_add, map_add, map_zsmul, map_zsmul, h, ih]

def inc : (div0Grp X).Carrier →+ (freeAbGrp X).Carrier :=
  AddMonoidHom.mk' (fun d => d.1) (fun _ _ => rfl)

def deg : (freeAbGrp X).Carrier →+ ℤ := AddMonoidHom.mk' freeAbDeg.toFun freeAbDeg.map_add

def proj (p : X) : (freeAbGrp X).Carrier →+ (div0Grp X).Carrier :=
  AddMonoidHom.mk' (fun d => ⟨d - deg d • gen p, by
    change deg (d - deg d • gen p) = 0
    rw [map_sub, map_zsmul, show deg (gen p) = 1 from rfl, smul_eq_mul, mul_one, sub_self]⟩)
    (by
      intro a b
      apply Subtype.ext
      change a+b - deg (a+b) • gen p = (a - deg a • gen p) + (b - deg b • gen p)
      rw [map_add, add_smul]
      abel)

lemma retractD (p : X) (d : (div0Grp X).Carrier) : proj p (inc d) = d := by
  apply Subtype.ext
  change inc d - deg (inc d) • gen p = inc d
  rw [show deg (inc d) = 0 from d.2, zero_smul, sub_zero]

def isoD (p : X) : AbIso (div0Grp X) (freeAbGrp {x // x ≠ p}) := by
  let f := liftF (G := freeAbGrp {x // x ≠ p}) (fun x : X => if h : x ≠ p then gen ⟨x,h⟩ else 0)
  let g := liftF (G := div0Grp X) (fun x : {x // x ≠ p} => proj p (gen x.val))
  have fp : f (gen p) = 0 := by simp [f,onGen]
  refine ⟨pack (f.comp inc), pack g, ?_, ?_⟩
  · intro d
    have e : ∀ a, (g.comp f) a = proj p a := by
      apply freeExt
      intro x
      by_cases h : x ≠ p
      · simp [f,g,onGen,h]
      · obtain rfl := not_ne_iff.mp h
        rw [AddMonoidHom.comp_apply, fp, map_zero]
        apply Subtype.ext
        change (0 : (freeAbGrp X).Carrier) = gen x - deg (gen x) • gen x
        rw [show deg (gen x) = 1 from rfl, one_smul, sub_self]
    exact (e (inc d)).trans (retractD p d)
  · apply freeExt ((f.comp inc).comp g) (AddMonoidHom.id _)
    intro x
    simp only [AddMonoidHom.comp_apply, g, onGen, AddMonoidHom.id_apply]
    change f (gen x.val - deg (gen x.val) • gen p) = gen x
    rw [map_sub, map_zsmul, fp, smul_zero, sub_zero]
    simp [f,onGen,x.property]

lemma splitD (p : X) (c : SymCocycle (div0Grp X) G) :
    Splits (schreierIn c) (schreierProj c) := by
  let u : X → (schreierExt c).Carrier := fun x => (G.zero, proj p (gen x))
  let f := liftF u
  refine ⟨pack (f.comp inc), fun d => ?_⟩
  have e : ∀ a, ((hom (schreierProj c)).comp f) a = proj p a := by
    apply freeExt
    intro x
    rw [AddMonoidHom.comp_apply]
    unfold f
    rw [onGen]
    rfl
  exact (e (inc d)).trans (retractD p d)

lemma cobD (p : X) (c : SymCocycle (div0Grp X) G) : IsCoboundary _ _ c := by
  obtain ⟨s,hs⟩ := splitD p c
  let f := fun x => (s.toFun x).1
  refine ⟨fun x => -f x, fun x y => ?_⟩
  change c.fn x y + -f (x+y) = -f x + -f y
  have e := congrArg (fun a : (schreierExt c).Carrier => a.1) (s.map_add x y)
  change f (x+y) = f x + f y + c.fn ((schreierProj c).toFun (s.toFun x))
    ((schreierProj c).toFun (s.toFun y)) at e
  rw [e, hs, hs]
  abel

def cls (c : SymCocycle A G) : Ext1Carrier A G := Quot.mk (CocycleRel A G) c

lemma eqZ (c : SymCocycle A G) : cls c = ext1Zero A G ↔ IsCoboundary A G c := by
  constructor
  · let test : Ext1Carrier A G → Prop := Quot.lift (IsCoboundary A G) (by
      intro a b r
      obtain ⟨f,hf⟩ := r
      change ∀ x y, a.fn x y + -b.fn x y + f (x+y) = f x + f y at hf
      apply propext
      constructor
      · rintro ⟨g,hg⟩
        refine ⟨fun x => g x - f x, fun x y => ?_⟩
        change b.fn x y + (g (x+y) - f (x+y)) = g x - f x + (g y - f y)
        have h : a.fn x y + g (x+y) = g x + g y := hg x y
        calc
          _ = (a.fn x y + g (x+y)) - (a.fn x y + -b.fn x y + f (x+y)) := by abel
          _ = _ := by rw [h,hf]; abel
      · rintro ⟨g,hg⟩
        refine ⟨fun x => g x + f x, fun x y => ?_⟩
        change a.fn x y + (g (x+y) + f (x+y)) = g x + f x + (g y + f y)
        have h : b.fn x y + g (x+y) = g x + g y := hg x y
        calc
          _ = (b.fn x y + g (x+y)) + (a.fn x y + -b.fn x y + f (x+y)) := by abel
          _ = _ := by rw [h,hf]; abel)
    intro e
    change test (cls c)
    rw [e]
    exact ⟨fun _ => G.zero, fun _ _ => rfl⟩
  · rintro ⟨f,hf⟩
    apply Quot.sound
    refine ⟨f, fun x y => ?_⟩
    change c.fn x y + -(0 : G.Carrier) + f (x+y) = f x + f y
    rw [neg_zero, add_zero]
    exact hf x y

lemma vanish (p : X) (e : Ext1Carrier (div0Grp X) G) : e = ext1Zero _ _ := by
  induction e using Quot.ind with | _ c =>
  exact (eqZ c).mpr (cobD p c)

lemma ses (c : SymCocycle A G) : ShortExactSeq (schreierIn c) (schreierProj c) := by
  refine ⟨fun _ _ h => congrArg Prod.fst h, ?_, fun x => ⟨(G.zero,x),rfl⟩⟩
  intro b
  exact ⟨fun h => ⟨b.1, Prod.ext rfl h.symm⟩, fun ⟨_,h⟩ => congrArg Prod.snd h.symm⟩

lemma connecting (p : X) (i : AbHom A (div0Grp X)) (q : AbHom (div0Grp X) B)
    (ex : ShortExactSeq i q) (sec : B.Carrier → (div0Grp X).Carrier)
    (hs : ∀ j, q.toFun (sec j) = j) (G : AbGrp) :
    ∃ δ : (homAbGrp A G).Carrier → Ext1Carrier B G,
      (∀ e, ∃ φ : AbHom A G, δ φ = e) ∧
      (∀ φ : AbHom A G, δ φ = ext1Zero B G ↔
        ∃ ψ : AbHom (div0Grp X) G, ∀ a, ψ.toFun (i.toFun a) = φ.toFun a) := by
  let I := hom i
  let Q := hom q
  have inj : Function.Injective I := fun _ _ => ex.1 _ _
  have qi (a) : Q (I a) = 0 := (ex.2.1 _).mpr ⟨a,rfl⟩
  let s := fun j => sec j - sec 0
  have sz : s 0 = 0 := sub_self _
  have qs (j) : Q (s j) = j := by
    have e : ∀ j, Q (sec j) = j := hs
    simp [s,e]
  have hr (d) : ∃ a, I a = d - s (Q d) := by
    apply (ex.2.1 _).mp
    change Q (d - s (Q d)) = 0
    rw [map_sub, qs, sub_self]
  choose r hr using hr
  let k := fun x y => r (s x + s y)
  have hk (x y) : I (k x y) = s x + s y - s (x+y) := by simp [k,hr,qs]
  have ra (d e) : r (d+e) = r d + r e + k (Q d) (Q e) := by
    apply inj
    simp only [map_add,hr,hk]
    abel
  have ri (a) : r (I a) = a := by
    apply inj
    rw [hr, qi, sz, sub_zero]
  have kc (x y z) : k y z + k x (y+z) = k x y + k (x+y) z := by
    apply inj
    simp only [map_add,hk,add_assoc]
    abel
  have kz : k 0 0 = 0 := by
    apply inj
    simp [hk,sz]
  let delta := fun (φ : AbHom A G) => show SymCocycle B G from
    ⟨fun x y => hom φ (k x y), by
      intro x y z
      change hom φ (k y z) + hom φ (k x (y+z)) = hom φ (k x y) + hom φ (k (x+y) z)
      rw [← map_add, ← map_add, kc],
     fun x y => congrArg (hom φ) (congrArg r (add_comm (s x) (s y))),
     by change hom φ (k 0 0) = 0; rw [kz,map_zero]⟩
  refine ⟨fun φ => cls (delta φ), ?_, ?_⟩
  · intro e
    induction e using Quot.ind with | _ c =>
    obtain ⟨f,hf⟩ := cobD p (ext1PullbackFun q c)
    change ∀ x y, c.fn (Q x) (Q y) + f (x+y) = f x + f y at hf
    have cz (x) : c.fn 0 x = 0 := by
      have h := c.cocycle 0 0 x
      change c.fn 0 x + c.fn 0 (0+x) = c.fn 0 0 + c.fn (0+0) x at h
      rw [zero_add, zero_add, show c.fn 0 0 = 0 from c.norm_zero, zero_add] at h
      exact add_right_cancel (h.trans (zero_add _).symm)
    have fi (a d) : f (I a + d) = f (I a) + f d := by
      have h := hf (I a) d
      rw [qi, cz, zero_add] at h
      exact h
    let φ : AbHom A G := ⟨fun a => f (I a), by
      intro a b
      change f (I (a+b)) = f (I a) + f (I b)
      rw [map_add,fi]⟩
    refine ⟨⟨fun a => -φ.toFun a, by
      intro a b
      change -hom φ (a+b) = -hom φ a + -hom φ b
      rw [map_add, neg_add]⟩, ?_⟩
    apply Quot.sound
    refine ⟨fun x => -f (s x), fun x y => ?_⟩
    change -f (I (k x y)) + -c.fn x y + -f (s (x+y)) = -f (s x) + -f (s y)
    have h := hf (s x) (s y)
    rw [qs,qs,show s x + s y = I (k x y) + s (x+y) by rw [hk,sub_add_cancel],fi] at h
    calc
      _ = -(c.fn x y + (f (I (k x y)) + f (s (x+y)))) := by abel
      _ = _ := by rw [h]; abel
  · intro φ
    change cls (delta φ) = _ ↔ _
    rw [eqZ]
    constructor
    · rintro ⟨f,hf⟩
      change ∀ x y, hom φ (k x y) + f (x+y) = f x + f y at hf
      have z := hf 0 0
      rw [kz,map_zero,zero_add,zero_add] at z
      have fz : f 0 = 0 := add_right_cancel (z.symm.trans (zero_add _).symm)
      refine ⟨⟨fun d => hom φ (r d) + f (Q d), ?_⟩, ?_⟩
      · intro d e
        change hom φ (r (d+e)) + f (Q (d+e)) =
          hom φ (r d) + f (Q d) + (hom φ (r e) + f (Q e))
        rw [ra,map_add,map_add,map_add,add_assoc, hf]
        abel
      · intro a
        change hom φ (r (I a)) + f (Q (I a)) = hom φ a
        rw [ri,qi,fz,add_zero]
    · rintro ⟨ψ,hψ⟩
      refine ⟨fun x => hom ψ (s x), fun x y => ?_⟩
      have h : hom ψ (I (k x y)) = hom φ (k x y) := hψ _
      change hom φ (k x y) + hom ψ (s (x+y)) = hom ψ (s x) + hom ψ (s y)
      rw [← h,hk,map_sub,map_add,sub_add_cancel]

lemma semiHom {u : B.Carrier} (L : AHPair A B u) (h : InPic0 L) (x y) :
    L.semi (A.add x y) = B.add (L.semi x) (L.semi y) := by
  rw [L.semi_add,h,show halfMul B u 0 = B.zero from rfl,B.add_comm _ B.zero,B.zero_add]

lemma prim {u : B.Carrier} (hu : B.add u u = B.zero) (L : AHPair A B u) :
    IsPrimitive hu L ↔ InPic0 L := by
  constructor
  · intro h x y
    have e := h.1 (x,A.zero) (A.zero,y)
    change L.form.eval (A.add x A.zero) (A.add A.zero y) =
      L.form.eval x A.zero + L.form.eval A.zero y at e
    rw [A.add_comm x,A.zero_add,A.zero_add] at e
    have a := L.form.add_left A.zero A.zero y
    have b := L.form.add_right x A.zero A.zero
    rw [A.zero_add] at a b
    omega
  · intro h
    constructor
    · intro x y
      change L.form.eval _ _ = L.form.eval _ _ + L.form.eval _ _
      rw [h,h,h,add_zero]
    · intro x
      exact semiHom L h x.1 x.2

def coord1 (x : z2Lattice.Carrier) : ℤ := x.1
def coord2 (x : z2Lattice.Carrier) : ℤ := x.2

def polar {u : B.Carrier} (hu : B.add u u = B.zero) : AHPair z2Lattice B u := by
  let m := halfMul B u
  have ma (a b : ℤ) : m (a+b) = B.add (m a) (m b) := by
    unfold m halfMul
    split_ifs <;> first | omega | exact hu.symm | exact (B.zero_add _).symm |
      exact (add_zero (M := B.Carrier) _).symm
  refine ⟨⟨fun x y => ((coord1 x) : ℤ)*(coord2 y) - (coord2 x)*(coord1 y), ?_, ?_, ?_⟩,
    fun x => m (((coord1 x) : ℤ)*(coord2 x)), ?_⟩
  · intro x y z
    change (((coord1 x) : ℤ)+(coord1 y))*(coord2 z) - (((coord2 x) : ℤ)+(coord2 y))*(coord1 z) = _
    ring
  · intro x y z
    change ((coord1 x) : ℤ)*(((coord2 y) : ℤ)+(coord2 z)) - ((coord2 x) : ℤ)*(((coord1 y) : ℤ)+(coord1 z)) = _
    ring
  · intro x
    ring
  · intro x y
    change m ((((coord1 x) : ℤ)+(coord1 y))*(((coord2 x) : ℤ)+(coord2 y))) = _
    rw [show (((coord1 x) : ℤ)+(coord1 y))*(((coord2 x) : ℤ)+(coord2 y)) =
      (((coord1 x) : ℤ)*(coord2 x) + ((coord1 y) : ℤ)*(coord2 y)) + (((coord1 x) : ℤ)*(coord2 y) - ((coord2 x) : ℤ)*(coord1 y)) +
        (((coord2 x) : ℤ)*(coord1 y) + ((coord2 x) : ℤ)*(coord1 y)) by ring, ma,ma,ma,
      show m (((coord2 x) : ℤ)*(coord1 y) + ((coord2 x) : ℤ)*(coord1 y)) = B.zero by
        unfold m halfMul
        rw [if_pos (by omega)], B.add_comm _ B.zero,B.zero_add]

def carry : SymCocycle z2AbGrp z2AbGrp :=
  ⟨fun a b => a && b, by intro a b c; cases a <;> cases b <;> cases c <;> rfl,
    by intro a b; cases a <;> cases b <;> rfl, rfl⟩

lemma nonzero : cls carry ≠ ext1Zero _ _ := by
  intro h
  obtain ⟨f,hf⟩ := (eqZ carry).mp h
  have a : xor false (f false) = xor (f false) (f false) := hf false false
  have b : xor true (f false) = xor (f true) (f true) := hf true true
  cases h₁ : f false <;> cases h₂ : f true <;> simp [h₁,h₂] at a b

def parity : AbHom (div0Grp Bool) z2AbGrp :=
  pack ((liftF (G := z2AbGrp) (fun x : Bool => x)).comp inc)

lemma onto : IsSurjective parity := by
  intro b
  change Bool at b
  refine ⟨proj false (gen b), ?_⟩
  let f := liftF (G := z2AbGrp) (fun x : Bool => x)
  change f (gen b - deg (gen b) • gen false) = b
  have h : f (gen false) = 0 := onGen (G := z2AbGrp) (fun x : Bool => x) false
  rw [map_sub,map_zsmul,h,smul_zero,sub_zero]
  exact onGen (G := z2AbGrp) (fun x : Bool => x) b

end OMA.Aux_mo_417721

open OMA.Aux_mo_417721

theorem OMA.solution : type_of% @OMA.S_mo_417721.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A B u hu
    refine ⟨prim hu, fun L h => ⟨⟨L.semi, semiHom L h⟩, fun _ => rfl⟩, ?_⟩
    intro φ
    let L : AHPair A B u :=
      ⟨⟨fun _ _ => 0, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl⟩,
        φ.toFun, by
          intro x y
          rw [φ.map_add, show halfMul B u 0 = B.zero from rfl, B.add_comm _ B.zero,B.zero_add]⟩
    exact ⟨L,(prim hu L).mpr (fun _ _ => rfl),fun _ => rfl,
      fun L' h e => ⟨(prim hu L').mp h,e⟩⟩
  · intro B u hu
    refine ⟨fun L h => (prim hu L).mp h _ _,polar hu,rfl,fun h => ?_⟩
    have e : ellipticDeg (polar hu) = 0 := (prim hu _).mp h _ _
    exact one_ne_zero (show (1 : ℤ) = 0 from e)
  · intro X _ p G
    exact ⟨⟨isoD p⟩, vanish p, fun c => ⟨ses c,splitD p c⟩,fun _ _ _ => vanish p _⟩
  · intro X _ p A B G i q ex s hs
    exact connecting p i q ex s hs G
  · refine ⟨parity, cls carry, onto, nonzero, vanish false _, ?_⟩
    rintro ⟨f,h⟩
    obtain ⟨x,hx⟩ := h (cls carry)
    obtain ⟨y,hy⟩ := h (ext1Zero _ _)
    exact nonzero (hx.symm.trans ((congrArg f ((vanish false x).trans
      (vanish false y).symm)).trans hy))
