import OMAStatements.S_mo_320766
import Mathlib

open OMA.S_mo_320766
namespace Descent
noncomputable section


local instance fld (K : FieldStruct) : Field K.Carrier :=
  letI : Zero K.Carrier := ⟨K.zero⟩
  letI : One K.Carrier := ⟨K.one⟩
  letI : Add K.Carrier := ⟨K.add⟩
  letI : Neg K.Carrier := ⟨K.neg⟩
  letI : Mul K.Carrier := ⟨K.mul⟩
  letI : Inv K.Carrier := ⟨K.inv⟩
  Field.ofMinimalAxioms _ K.add_assoc K.zero_add K.add_left_neg K.mul_assoc
    K.mul_comm K.one_mul K.mul_inv_cancel K.inv_zero K.left_distrib ⟨_, _, K.zero_ne_one⟩

lemma art (K : FieldStruct) {T : Type} (e : T) (m : T → T → T)
    (l : ∀ x, m e x = x) (r : ∀ x, m x e = x) (n : Nat) (f : Fin n → T → K.Carrier)
    (u : ∀ i, f i e = 1) (v : ∀ i x y, f i (m x y) = f i x * f i y)
    (d : ∀ i j, i ≠ j → ∃ x, f i x ≠ f j x)
    (c : Fin n → K.Carrier)
    (h : ∀ x, fieldFinSum K (fun i => K.mul (c i) (f i x)) = K.zero) :
    ∀ i, c i = K.zero := by
  have S : ∀ r (g : Fin r → K.Carrier), fieldFinSum K g = ∑ i, g i := by
    intro r
    induction r with
    | zero => intro g; rw [fieldFinSum, Finset.sum_of_isEmpty]; rfl
    | succ r ih => intro g; rw [fieldFinSum, ih, Fin.sum_univ_castSucc]; rfl
  let _ : MulOneClass T := { mul := m, one := e, one_mul := l, mul_one := r }
  let F : Fin n → T →* K.Carrier := fun i => ⟨⟨f i, u i⟩, v i⟩
  have I : Function.Injective F := by
    intro i j hij
    by_contra ne
    obtain ⟨x,hx⟩ := d i j ne
    exact hx (DFunLike.congr_fun hij x)
  apply Fintype.linearIndependent_iff.mp ((linearIndependent_monoidHom T K.Carrier).comp F I) c
  ext x
  rw [Finset.sum_apply]
  exact (S _ _).symm.trans (h x)

variable {k : FieldStruct}
local instance ag (A : KAlg k) : AddCommGroup A.Carrier :=
  letI : Zero A.Carrier := ⟨A.zero⟩
  letI : Add A.Carrier := ⟨A.add⟩
  letI : Neg A.Carrier := ⟨A.neg⟩
  { add_assoc := A.add_assoc, add_comm := A.add_comm, zero_add := A.zero_add
    add_zero := fun a => (A.add_comm _ _).trans (A.zero_add a)
    neg_add_cancel := A.add_left_neg
    nsmul := nsmulRec, zsmul := zsmulRec }

local instance sm (A : KAlg k) : SMul k.Carrier A.Carrier := ⟨A.smul⟩
local instance md (A : KAlg k) : Module k.Carrier A.Carrier :=
  Module.ofMinimalAxioms A.smul_add A.add_smul A.smul_mul_assoc A.smul_one

variable (E : GaloisExt k) (A : KAlg k)
abbrev BC := BaseChangeCarrier A E.toFieldExt
abbrev L := List (A.Carrier × E.K.Carrier)
abbrev mk (l : L E A) : BC E A := Quot.mk _ l
abbrev pt (a : A.Carrier) (c : E.K.Carrier) : BC E A := mk E A [(a,c)]

local instance zz : Zero (BC E A) := ⟨mk E A []⟩
local instance aa : Add (BC E A) where
  add := Quot.lift (fun l => Quot.lift (fun r => mk E A (l ++ r))
    (fun _ _ h => Quot.sound (.append_congr (.refl _) h)))
    (fun _ _ h => funext fun z => Quot.inductionOn z fun _ =>
      Quot.sound (.append_congr h (.refl _)))
local instance mon : AddCommMonoid (BC E A) where
  add_assoc := by
    intro x y z
    induction x using Quot.inductionOn with | _ l =>
      induction y using Quot.inductionOn with | _ r =>
        induction z using Quot.inductionOn with | _ t =>
          exact congrArg (mk E A) (List.append_assoc l r t)
  add_comm := fun x y => Quot.inductionOn x fun l => Quot.inductionOn y fun r =>
    Quot.sound (TensorRel.append_comm l r)
  zero_add := fun x => Quot.inductionOn x fun _ => rfl
  add_zero := fun x => Quot.inductionOn x fun l => congrArg (mk E A) (List.append_nil l)
  nsmul := nsmulRec

abbrev ev (i : KAlgHom A E.toKAlg) := evalAtTensor A E.toFieldExt i
lemma ep (i : KAlgHom A E.toKAlg) (a : A.Carrier) (c : E.K.Carrier) :
    ev E A i (pt E A a c) = c * i.toFun a := add_zero _
lemma ea (i : KAlgHom A E.toKAlg) (x y : BC E A) :
    ev E A i (x+y) = ev E A i x + ev E A i y := by
  induction x using Quot.inductionOn with | _ l =>
    induction y using Quot.inductionOn with | _ r =>
      induction l with
      | nil => exact (zero_add _).symm
      | cons p l ih =>
        change p.2 * i.toFun p.1 + ev E A i (mk E A l + mk E A r) =
          p.2 * i.toFun p.1 + ev E A i (mk E A l) + _
        rw [ih, add_assoc]

def emb : k.Carrier →+* E.K.Carrier where
  toFun := E.embed
  map_zero' := E.embed_zero
  map_one' := E.embed_one
  map_add' := E.embed_add
  map_mul' := E.embed_mul

def aut (s : Fin E.G.order) : E.K.Carrier →+* E.K.Carrier where
  toFun := E.act s
  map_zero' := E.act_zero s
  map_one' := E.act_one_val s
  map_add' := E.act_add s
  map_mul' := E.act_mul_val s

lemma perm (s : Fin E.G.order) {B : Type} [AddCommMonoid B] (f : Fin E.G.order → B) :
    ∑ t, f (E.G.mul s t) = ∑ t, f t := by
  apply Equiv.sum_comp (Equiv.ofBijective (E.G.mul s)
    (Finite.injective_iff_bijective.mp (Function.LeftInverse.injective
      (g := E.G.mul (E.G.inv s)) (by
        intro t
        rw [← E.G.mul_assoc, E.G.mul_left_inv, E.G.one_mul])))) f

lemma traceEx (x : E.K.Carrier) : ∃ r, emb E r = ∑ s, aut E s x := by
  apply E.fixed_field
  intro t
  change aut E t _ = _
  rw [map_sum, ← perm E t (fun s => aut E s x)]
  exact Finset.sum_congr rfl fun s _ => (E.act_mul t s x).symm

def tr (x : E.K.Carrier) := (traceEx E x).choose
lemma te (x : E.K.Carrier) : emb E (tr E x) = ∑ s, aut E s x := (traceEx E x).choose_spec

lemma tz : tr E 0 = 0 := (emb E).injective (by simp [te])
lemma ta (x y : E.K.Carrier) : tr E (x+y) = tr E x + tr E y :=
  (emb E).injective (by simp [te, Finset.sum_add_distrib])
lemma ts (r : k.Carrier) (x : E.K.Carrier) : tr E (emb E r * x) = r * tr E x := by
  apply (emb E).injective
  simp only [te, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => congrArg (· * aut E s x) (E.act_embed s r)

def proj (b : E.K.Carrier) : BC E A → A.Carrier :=
  let F := fun l : L E A => (l.map fun p => tr E (b*p.2) • p.1).sum
  Quot.lift F (by
    intro l r h
    have app (x y) : F (x ++ y) = F x + F y := by simp [F]
    induction h with
    | refl => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ i j => exact i.trans j
    | append_congr _ _ i j => rw [app, app, i, j]
    | append_comm => rw [app, app, add_comm]
    | add_left x y c =>
      change F [(x+y,c)] = _
      simp [F, smul_add]
    | add_right x y z =>
      change F [(x,y+z)] = _
      simp [F, mul_add, ta, add_smul]
    | zero_left c =>
      change F [(0,c)] = _
      simp [F]
    | zero_right a =>
      change F [(a,0)] = _
      simp [F, tz]
    | smul_mid r a c =>
      change F [(r • a,c)] = F [(a,emb E r * c)]
      simp [F, mul_left_comm b (emb E r), ts, smul_smul, mul_comm (tr E _) r])

lemma pp (b : E.K.Carrier) (a : A.Carrier) (c : E.K.Carrier) :
    proj E A b (pt E A a c) = tr E (b*c) • a := add_zero _

abbrev P := List (E.K.Carrier × E.K.Carrier)
def comb (l : P E) (f : E.K.Carrier → E.K.Carrier) :=
  (l.map fun p => p.2 * f p.1).sum
lemma dual : ∃ l : P E, ∀ c, comb E l (fun b => emb E (tr E (b*c))) = c := by
  obtain ⟨z,h⟩ := E.galois_split (fun s => if s = E.G.one then 1 else 0)
  induction z using Quot.inductionOn with | _ l =>
    refine ⟨l, fun c => ?_⟩
    have H (s) : comb E l (aut E s) = if s = E.G.one then 1 else 0 := by
      refine Eq.trans ?_ (h s)
      clear h
      induction l with
      | nil => rfl
      | cons p l ih => exact congrArg (p.2 * aut E s p.1 + ·) ih
    calc
      _ = ∑ s, comb E l (aut E s) * aut E s c := by
        clear H h
        induction l with
        | nil => simp [comb]
        | cons p l ih =>
          simp only [comb, List.map_cons, List.sum_cons, te, map_mul, Finset.mul_sum,
            add_mul, mul_assoc, Finset.sum_add_distrib] at *
          rw [ih]
      _ = c := by simp [H]; exact E.act_one c

lemma sep {z w : BC E A} (h : ∀ b, proj E A b z = proj E A b w) : z = w := by
  obtain ⟨l,H⟩ := dual E
  let R := fun (t : P E) (x : BC E A) =>
    (t.map fun p => pt E A (proj E A p.1 x) p.2).sum
  have recov (x : BC E A) : R l x = x := by
    induction x using Quot.inductionOn with | _ u =>
      induction u with
      | nil =>
        have Z (t : P E) : R t (mk E A []) = 0 := by
          induction t with
          | nil => rfl
          | cons p t ih =>
            change pt E A A.zero p.2 + R t _ = _
            rw [ih, add_zero]
            exact Quot.sound (.zero_left _)
        exact Z l
      | cons p u ih =>
        have D (t : P E) : R t (mk E A (p::u)) =
            pt E A p.1 (comb E t (fun b => emb E (tr E (b*p.2)))) + R t (mk E A u) := by
          induction t with
          | nil =>
            exact (show pt E A p.1 0 + (0 : BC E A) = 0 from
              (add_zero _).trans (Quot.sound (.zero_right _))).symm
          | cons q t it =>
            let r := tr E (q.1*p.2)
            let c := comb E t (fun b => emb E (tr E (b*p.2)))
            let a := proj E A q.1 (mk E A u)
            change pt E A (A.add (A.smul r p.1) a) q.2 + R t _ =
              pt E A p.1 (q.2 * emb E r + c) + (pt E A a q.2 + R t _)
            rw [it, mul_comm q.2]
            have h1 : pt E A (A.add (A.smul r p.1) a) q.2 =
                pt E A (A.smul r p.1) q.2 + pt E A a q.2 := Quot.sound (.add_left ..)
            have h2 : pt E A (A.smul r p.1) q.2 = pt E A p.1 (emb E r * q.2) :=
              Quot.sound (.smul_mid ..)
            have h3 : pt E A p.1 (emb E r * q.2 + c) =
                pt E A p.1 (emb E r * q.2) + pt E A p.1 c := Quot.sound (.add_right ..)
            rw [h1,h2,h3]
            unfold c
            ac_rfl
        rw [D, H, ih]
        rfl
  rw [← recov z, ← recov w]
  simp only [R, h]

lemma formula (i : KAlgHom A E.toKAlg) (b : E.K.Carrier) (z : BC E A) :
    i.toFun (proj E A b z) =
    ∑ s, aut E s (b * ev E A (piAction E A (E.G.inv s) i) z) := by
  induction z using Quot.inductionOn with | _ l =>
    induction l with
    | nil =>
      change i.toFun A.zero = ∑ s, aut E s (b * 0)
      rw [i.map_zero]
      simp
      rfl
    | cons p l ih =>
      change i.toFun (A.add (A.smul (tr E (b*p.2)) p.1) (proj E A b (mk E A l))) =
        ∑ s, aut E s (b * (p.2 * aut E (E.G.inv s) (i.toFun p.1) +
          ev E A (piAction E A (E.G.inv s) i) (mk E A l)))
      rw [i.map_add, i.map_smul]
      change emb E (tr E (b*p.2)) * i.toFun p.1 + _ = _
      rw [ih, te, Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro s _
      have ri : E.G.mul s (E.G.inv s) = E.G.one := by
        have inj : Function.Injective (E.G.mul (E.G.inv s)) :=
          Function.LeftInverse.injective (g := E.G.mul (E.G.inv (E.G.inv s))) (by
            intro t
            rw [← E.G.mul_assoc, E.G.mul_left_inv, E.G.one_mul])
        apply inj
        rw [← E.G.mul_assoc, E.G.mul_left_inv, E.G.one_mul, E.G.mul_one]
      have inv (x) : aut E s (aut E (E.G.inv s) x) = x :=
        (E.act_mul _ _ x).symm.trans (by rw [ri, E.act_one])
      rw [mul_add, map_add, ← mul_assoc, map_mul (aut E s) (b*p.2), inv]

lemma norm : ∃ b, tr E b = 1 := by
  obtain ⟨l,H⟩ := dual E
  have N : ∃ x, tr E x ≠ 0 := by
    by_contra! h
    have := H 1
    simp [comb,h] at this
  obtain ⟨x,hx⟩ := N
  exact ⟨_, (ts E (tr E x)⁻¹ x).trans (inv_mul_cancel₀ hx)⟩

lemma hext {i j : KAlgHom A E.toKAlg} (h : ∀ a, i.toFun a = j.toFun a) : i = j := by
  cases i
  cases j
  congr
  exact funext h

lemma recon (h : Function.Bijective (evalComparison E A)) :
    IsBijective (reconMap E A).toFun := by
  obtain ⟨b,hb⟩ := norm E
  constructor
  · intro a d H
    have e : pt E A a 1 = pt E A d 1 := by
      apply h.1
      funext i
      change ev E A i _ = ev E A i _
      rw [ep, ep]
      exact congrArg (fun f => (1 : E.K.Carrier) * f.val i)
        (show (reconMap E A).toFun a = (reconMap E A).toFun d from H)
    have := congrArg (proj E A b) e
    simpa [pp,hb] using this
  · intro f
    obtain ⟨z,hz⟩ := h.2 f.val
    refine ⟨proj E A b z, Subtype.ext (funext fun i => ?_)⟩
    change i.toFun _ = f.val i
    rw [formula]
    have H (s) : ev E A (piAction E A (E.G.inv s) i) z =
        aut E (E.G.inv s) (f.val i) :=
      (congrFun hz _).trans (f.property _ _)
    have inv (s) (x) : aut E s (aut E (E.G.inv s) x) = x := by
      apply (aut E (E.G.inv s)).injective
      exact (E.act_mul _ _ _).symm.trans (by rw [E.G.mul_left_inv, E.act_one])
    simp only [H, map_mul, inv, ← Finset.sum_mul, ← te, hb, map_one, one_mul]

variable (X : FinGSet E.G)
abbrev B := MapGAlg E (Fin X.size) X.act
def atX (x : Fin X.size) : KAlgHom (B E X) E.toKAlg :=
  ⟨fun f => f.val x,rfl,rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩
lemma eqv (s x) : atX E X (X.act s x) = piAction E (B E X) s (atX E X x) :=
  hext _ _ fun f => f.property s x

def avg (f : Fin X.size → E.K.Carrier) (b : E.K.Carrier) : (B E X).Carrier :=
  ⟨fun x => ∑ s, aut E s (b * f (X.act (E.G.inv s) x)), by
    intro t x
    change _ = aut E t _
    dsimp only
    rw [map_sum, ← perm E t (fun s => aut E s (b * f (X.act (E.G.inv s) (X.act t x))))]
    apply Finset.sum_congr rfl
    intro s _
    have H : E.G.mul (E.G.inv (E.G.mul t s)) t = E.G.inv s := by
      have right (a) : E.G.mul a (E.G.inv a) = E.G.one := by
        calc
          _ = E.G.mul E.G.one (E.G.mul a (E.G.inv a)) := (E.G.one_mul _).symm
          _ = _ := by
            rw [← E.G.mul_left_inv (E.G.inv a), E.G.mul_assoc, ← E.G.mul_assoc (E.G.inv a) a,
              E.G.mul_left_inv, E.G.one_mul, E.G.mul_left_inv]
      rw [← E.G.mul_one (E.G.mul _ t), ← right s, ← E.G.mul_assoc, E.G.mul_assoc _ t,
        E.G.mul_left_inv, E.G.one_mul]
    rw [← X.act_mul, H]
    exact E.act_mul _ _ _⟩

lemma desc : Function.Bijective (descentComparison E X) := by
  constructor
  · intro z w h
    apply sep
    intro b
    apply Subtype.ext
    funext x
    change (atX E X x).toFun _ = (atX E X x).toFun _
    rw [formula, formula]
    apply Finset.sum_congr rfl
    intro s _
    rw [← eqv]
    exact congrArg (fun y => aut E s (b*y)) (congrFun h _)
  · intro f
    obtain ⟨z,h⟩ := E.galois_split (fun s => if s = E.G.one then 1 else 0)
    induction z using Quot.inductionOn with | _ u =>
      refine ⟨(u.map fun p => pt E (B E X) (avg E X f p.1) p.2).sum, ?_⟩
      funext x
      let g := fun s => aut E s (f (X.act (E.G.inv s) x))
      change ev E (B E X) (atX E X x) _ = _
      calc
        _ = ∑ s, ev E E.toKAlg (E.actHom s) (mk E E.toKAlg u) * g s := by
          clear h
          induction u with
          | nil =>
            change (0 : E.K.Carrier) = ∑ s, 0 * g s
            simp
          | cons p u ih =>
            simp only [List.map_cons, List.sum_cons, ea, ep, ih]
            have Hs (s) : ev E E.toKAlg (E.actHom s) (mk E E.toKAlg (p::u)) =
                p.2 * aut E s p.1 + ev E E.toKAlg (E.actHom s) (mk E E.toKAlg u) := rfl
            change p.2 * (∑ s, aut E s (p.1 * f (X.act (E.G.inv s) x))) + _ = _
            simp only [Hs, map_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum,
              mul_assoc, g]
        _ = f x := by
          change (∀ s, ev E E.toKAlg (E.actHom s) (mk E E.toKAlg u) = _) at h
          have io : E.G.inv E.G.one = E.G.one :=
            (E.G.mul_one _).symm.trans (E.G.mul_left_inv _)
          simp [h,g,io,X.act_one]
          exact E.act_one _

lemma em (i : KAlgHom A E.toKAlg) (l r : L E A) :
    ev E A i (mk E A (rawTensorMul A E.toFieldExt l r)) =
      ev E A i (mk E A l) * ev E A i (mk E A r) := by
  induction l with
  | nil => exact (zero_mul _).symm
  | cons p l ih =>
    let f := fun q : A.Carrier × E.K.Carrier => (A.mul p.1 q.1, E.K.mul p.2 q.2)
    change ev E A i (mk E A (r.map f) + mk E A (rawTensorMul A E.toFieldExt l r)) =
      (p.2 * i.toFun p.1 + ev E A i (mk E A l)) * _
    rw [ea,ih,add_mul]
    congr 1
    clear ih
    induction r with
    | nil => exact (mul_zero _).symm
    | cons q r ir =>
      change p.2*q.2 * i.toFun (A.mul p.1 q.1) + ev E A i (mk E A (r.map f)) =
        _ * (q.2 * i.toFun q.1 + ev E A i (mk E A r))
      rw [ir,i.map_mul,mul_add]
      exact congrArg (· + _) (mul_mul_mul_comm p.2 q.2 (i.toFun p.1) (i.toFun q.1))

lemma es (i : KAlgHom A E.toKAlg) (l : L E A) (c : E.K.Carrier) :
    ev E A i (mk E A (rawTensorSmul A E.toFieldExt c l)) =
      c * ev E A i (mk E A l) := by
  induction l with
  | nil => exact (mul_zero _).symm
  | cons p l ih =>
    change c*p.2*i.toFun p.1 + ev E A i (mk E A (rawTensorSmul A E.toFieldExt c l)) =
      c * (p.2*i.toFun p.1 + ev E A i (mk E A l))
    rw [ih,mul_add,mul_assoc]

lemma en (i : KAlgHom A E.toKAlg) (l : L E A) :
    ev E A i (mk E A (rawTensorNeg A E.toFieldExt l)) =
      -ev E A i (mk E A l) := by
  induction l with
  | nil => exact (neg_zero).symm
  | cons p l ih =>
    change -p.2*i.toFun p.1 + ev E A i (mk E A (rawTensorNeg A E.toFieldExt l)) =
      -(p.2*i.toFun p.1 + ev E A i (mk E A l))
    rw [ih,neg_mul,neg_add]

variable {n : Nat}
abbrev coord (t : Fin n → KAlgHom A E.toKAlg) (z : BC E A) (j : Fin n) :=
  ev E A (t j) z

lemma classify (t : Fin n → KAlgHom A E.toKAlg)
    (h : Function.Bijective (coord E A t)) : Function.Bijective t := by
  let e := Equiv.ofBijective _ h
  have he (f) (j) : ev E A (t j) (e.symm f) = f j := congrFun (e.apply_symm_apply f) j
  constructor
  · intro j k hj
    have H := he (Pi.single j 1) k
    rw [← hj, he] at H
    by_contra hn
    simp [Ne.symm hn] at H
  intro i
  let F : (Fin n → E.K.Carrier) →+ E.K.Carrier :=
    { toFun := fun f => ev E A i (e.symm f)
      map_zero' := by
        have Z : e.symm 0 = 0 := e.symm_apply_eq.mpr rfl
        rw [Z]
        rfl
      map_add' := by
        intro f g
        have D : e.symm (f+g) = e.symm f + e.symm g := by
          apply h.1
          funext j
          simp only [coord, he, ea, Pi.add_apply]
        rw [D,ea] }
  have one : F 1 = 1 := by
    have O (j : KAlgHom A E.toKAlg) : ev E A j (pt E A A.one 1) = 1 := by
      rw [ep, one_mul,j.map_one]
      rfl
    have D : e.symm 1 = pt E A A.one 1 := by
      apply h.1
      funext j
      exact (he _ _).trans (O _).symm
    exact (congrArg (ev E A i) D).trans (O _)
  have ex : ∃ j, F (Pi.single j 1) ≠ 0 := by
    by_contra! H
    have S : (∑ j : Fin n, Pi.single j (1 : E.K.Carrier)) = 1 := by
      funext x
      simp [Finset.sum_apply, Pi.single_apply]
    rw [← S,map_sum] at one
    simp [H] at one
  obtain ⟨j,hj⟩ := ex
  refine ⟨j, hext E A fun a => ?_⟩
  let d : Fin n → E.K.Carrier := Pi.single j 1
  obtain ⟨l,hl⟩ : ∃ l, mk E A l = e.symm d := Quot.exists_rep _
  let M := rawTensorMul A E.toFieldExt [(a,1)] l
  let S := rawTensorSmul A E.toFieldExt ((t j).toFun a) l
  have D : mk E A M = mk E A S := by
    apply h.1
    funext x
    unfold coord M S
    rw [em,es,hl,he]
    change ev E A (t x) (pt E A a 1) * d x = _
    rw [ep,one_mul]
    by_cases hx : x = j
    · rw [hx]
    · simp [d, hx]
  have H := congrArg (ev E A i) D
  unfold M S at H
  rw [em,es,hl] at H
  change ev E A i (pt E A a 1) * F d = _ at H
  rw [ep,one_mul] at H
  exact mul_right_cancel₀ hj H.symm

lemma split (t : Fin n → KAlgHom A E.toKAlg)
    (h : Function.Bijective (coord E A t)) :
    ∃ S : SplitEtaleAlg E, S.alg = A ∧ S.deg = n := by
  let C := ProdKAlg E.K n
  let e : BC E A ≃ C.Carrier := Equiv.ofBijective _ h
  let D : KAlg E.K :=
    { Carrier := BC E A
      zero := e.symm C.zero
      one := e.symm C.one
      add := fun x y => e.symm (C.add (e x) (e y))
      neg := fun x => e.symm (C.neg (e x))
      mul := fun x y => e.symm (C.mul (e x) (e y))
      smul := fun r x => e.symm (C.smul r (e x))
      add_assoc := by intros; simp [C.add_assoc]
      add_comm := by intros; simp [C.add_comm]
      zero_add := by intros; simp [C.zero_add]
      add_left_neg := by intros; simp [C.add_left_neg]
      mul_assoc := by intros; simp [C.mul_assoc]
      mul_comm := by intros; simp [C.mul_comm]
      one_mul := by intros; simp [C.one_mul]
      left_distrib := by intros; simp [C.left_distrib]
      smul_one := by intros; simp [C.smul_one]
      smul_mul_assoc := by intros; simp [C.smul_mul_assoc]
      smul_add := by intros; simp [C.smul_add]
      add_smul := by intros; simp [C.add_smul]
      smul_mul_left := by intros; simp [C.smul_mul_left] }
  have iso : KAlgIso D C := by
    refine ⟨⟨e, e.apply_symm_apply _, e.apply_symm_apply _, fun _ _ => e.apply_symm_apply _,
    fun _ _ => e.apply_symm_apply _, fun _ _ => e.apply_symm_apply _⟩,
    ⟨e.symm,rfl,rfl,?_,?_,?_⟩, e.apply_symm_apply,e.symm_apply_apply⟩
    all_goals intros; simp [D]
  refine ⟨⟨A,n,⟨D,rfl,?_,?_,?_,?_,?_,?_⟩,iso⟩,rfl,rfl⟩
  · exact e.symm_apply_eq.mpr rfl
  · apply e.symm_apply_eq.mpr
    funext j
    change (1 : E.K.Carrier) = ev E A (t j) (pt E A A.one 1)
    rw [ep,one_mul,(t j).map_one]
    rfl
  · intro l r
    exact e.symm_apply_eq.mpr (funext fun j => (ea E A (t j) (mk E A l) (mk E A r)).symm)
  · intro l
    exact e.symm_apply_eq.mpr (funext fun j => (en E A (t j) l).symm)
  · intro l r
    exact e.symm_apply_eq.mpr (funext fun j => (em E A (t j) l r).symm)
  · intro c l
    exact e.symm_apply_eq.mpr (funext fun j => (es E A (t j) l c).symm)

lemma coords (S : SplitEtaleAlg E) :
    ∃ t : Fin S.deg → KAlgHom S.alg E.toKAlg, Function.Bijective (coord E S.alg t) := by
  let b := S.bc
  let F := S.splitIso.hom
  let q : BC E S.alg ≃ b.alg.Carrier := Equiv.cast b.carrier_eq.symm
  let P := fun a => q (pt E S.alg a 1)
  have add (l r : L E S.alg) :
      q (mk E S.alg (l ++ r)) = b.alg.add (q (mk E S.alg l)) (q (mk E S.alg r)) :=
    (b.add_eq l r).symm
  have smul (c) (l : L E S.alg) :
      q (mk E S.alg (rawTensorSmul S.alg E.toFieldExt c l)) =
        b.alg.smul c (q (mk E S.alg l)) := (b.smul_eq c l).symm
  have mul (a d) : P (S.alg.mul a d) = b.alg.mul (P a) (P d) := by
    refine Eq.trans ?_ (b.mul_eq [(a,1)] [(d,1)]).symm
    change P _ = q (pt E S.alg _ ((1 : E.K.Carrier) * 1))
    rw [one_mul]
  have scale (a c) : q (pt E S.alg a c) = b.alg.smul c (P a) := by
    refine Eq.trans ?_ (smul c [(a,1)])
    change _ = q (pt E S.alg a (c * 1))
    rw [mul_one]
  let t : Fin S.deg → KAlgHom S.alg E.toKAlg := fun j =>
    { toFun := fun a => F.toFun (P a) j
      map_zero := by
        have Z : P S.alg.zero = b.alg.zero :=
          (congrArg q (Quot.sound (.zero_left _))).trans b.zero_eq.symm
        rw [Z,F.map_zero]
        rfl
      map_one := by
        have O : P S.alg.one = b.alg.one := b.one_eq.symm
        rw [O,F.map_one]
        rfl
      map_add := by
        intro a d
        have D : P (S.alg.add a d) = b.alg.add (P a) (P d) :=
          (congrArg q (Quot.sound (.add_left ..))).trans (add [(a,1)] [(d,1)])
        rw [D,F.map_add]
        rfl
      map_mul := by intros; rw [mul,F.map_mul]; rfl
      map_smul := by
        intro r a
        have D : P (S.alg.smul r a) = b.alg.smul (E.embed r) (P a) := by
          refine (congrArg q (Quot.sound (TensorRel.smul_mid r a E.K.one))).trans ?_
          change q (pt E S.alg a (E.embed r * 1)) = _
          rw [mul_one,scale]
        rw [D,F.map_smul]
        rfl }
  refine ⟨t, ?_⟩
  have H : coord E S.alg t = F.toFun ∘ q := by
    funext z j
    induction z using Quot.inductionOn with | _ l =>
      change ev E S.alg (t j) (mk E S.alg l) = F.toFun (q (mk E S.alg l)) j
      induction l with
      | nil =>
        have Z : q (mk E S.alg []) = b.alg.zero := b.zero_eq.symm
        rw [Z,F.map_zero]
        rfl
      | cons p l ih =>
        change p.2 * (t j).toFun p.1 + ev E S.alg (t j) (mk E S.alg l) =
          F.toFun (q (mk E S.alg ([p] ++ l))) j
        rw [add,F.map_add,ih]
        have D : q (mk E S.alg [p]) = b.alg.smul p.2 (P p.1) := scale _ _
        change _ = F.toFun (q (mk E S.alg [p])) j + F.toFun (q (mk E S.alg l)) j
        rw [D,F.map_smul]
        rfl
  rw [H]
  exact (show Function.Bijective F.toFun from
    ⟨Function.LeftInverse.injective S.splitIso.inv_hom,
      Function.RightInverse.surjective S.splitIso.hom_inv⟩).comp q.bijective

def pack (T : Type) [Field T] : FieldStruct :=
  ⟨T,Classical.typeDecidableEq _,0,1,(· + ·),Neg.neg,(· * ·),Inv.inv,
    add_assoc,add_comm,zero_add,neg_add_cancel,mul_assoc,mul_comm,one_mul,
    mul_add,zero_ne_one,fun _ => mul_inv_cancel₀,inv_zero⟩

def two : FinGroup :=
  ⟨2,by decide,0,(· + ·),Neg.neg,add_assoc,zero_add,add_zero,neg_add_cancel⟩

def extC : FieldExt (pack ℝ) :=
  ⟨pack ℂ,Complex.ofReal, Complex.ofReal_zero, Complex.ofReal_one,
    Complex.ofReal_add, Complex.ofReal_mul⟩

open scoped ComplexConjugate
def tau (s : Fin 2) (z : ℂ) := if s = 0 then z else conj z

def gal : GaloisExt (pack ℝ) where
  toFieldExt := extC
  G := two
  act := tau
  act_one := by intro x; rfl
  act_mul := by
    intro s t x
    change ℂ at x
    change Fin 2 at s t
    change tau (s+t) x = tau s (tau t x)
    fin_cases s <;> fin_cases t <;> norm_num [tau, show (1:Fin 2)+1 = 0 by decide]
  act_zero := by intro s; change tau s 0 = 0; simp [tau]
  act_one_val := by intro s; change tau s 1 = 1; simp [tau]
  act_add := by
    intro s x y
    change ℂ at x y
    change Fin 2 at s
    change tau s (x+y) = tau s x + tau s y
    unfold tau
    split <;> simp
  act_mul_val := by
    intro s x y
    change Fin 2 at s
    change ℂ at x y
    change tau s (x*y) = tau s x * tau s y
    unfold tau
    split <;> simp
  act_embed := by
    intro s r
    change ℝ at r
    change tau s (Complex.ofReal r) = Complex.ofReal r
    simp [tau]
  fixed_field := by
    intro x h
    change ℂ at x
    have H : conj x = x := h (1 : Fin 2)
    exact ⟨x.re, Complex.conj_eq_iff_re.mp H⟩
  galois_split := by
    intro f
    change Fin 2 → ℂ at f
    let a := (f 0 + f 1)/2
    let b := (f 1 - f 0)*Complex.I/2
    refine ⟨Quot.mk (TensorRel extC.toKAlg extC) [((1 : ℂ),a),(Complex.I,b)], ?_⟩
    intro s
    change Fin 2 at s
    change a * tau s 1 + (b * tau s Complex.I + 0) = f s
    fin_cases s <;> norm_num [tau,a,b] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

lemma exampleTwo (ho : E.G.order = 2) :
    ∃ S : SplitEtaleAlg E, E.G.order = 2 ∧ S.deg = 2 ∧
       ∃ i j : KAlgHom S.alg E.toKAlg, ∃ a, i.toFun a ≠ j.toFun a := by
  let Y : FinGSet E.G := ⟨2,fun _ x => x,fun _ => rfl,fun _ _ _ => rfl⟩
  obtain ⟨S,_,hs⟩ := split E (B E Y) (atX E Y) (desc E Y)
  obtain ⟨t,h⟩ := coords E S
  have H := (classify E S.alg t h).1
  change S.deg = 2 at hs
  let i : Fin S.deg := ⟨0,by omega⟩
  let j : Fin S.deg := ⟨1,by omega⟩
  refine ⟨S,ho,hs,t i,t j,?_⟩
  by_contra! h'
  exact (show i ≠ j by simp [i,j]) (H (hext E _ h'))

lemma action (s : Fin E.G.order) (l : L E A) :
    evalComparison E A (mk E A (rawTensorAct A E s l)) =
    semilinAction E _ (piAction E A) s (evalComparison E A (mk E A l)) := by
  funext i
  let j := piAction E A (E.G.inv s) i
  change ev E A i (mk E A (rawTensorAct A E s l)) = aut E s (ev E A j (mk E A l))
  induction l with
  | nil => exact (map_zero (aut E s)).symm
  | cons p l ih =>
    change aut E s p.2 * i.toFun p.1 + ev E A i (mk E A (rawTensorAct A E s l)) =
      aut E s (p.2 * j.toFun p.1 + ev E A j (mk E A l))
    have inv : aut E s (j.toFun p.1) = i.toFun p.1 := by
      apply (aut E (E.G.inv s)).injective
      exact (E.act_mul _ _ _).symm.trans (by rw [E.G.mul_left_inv, E.act_one]; rfl)
    rw [ih,map_add,map_mul,inv]

lemma natural (C : KAlg k) (f : KAlgHom A C) (l : L E A) (i : KAlgHom C E.toKAlg) :
    ev E C i (mk E C (l.map (fun p => (f.toFun p.1,p.2)))) =
      ev E A (i.comp f) (mk E A l) := by
  induction l with
  | nil => rfl
  | cons p l ih => exact congrArg (p.2 * i.toFun (f.toFun p.1) + ·) ih

end
end Descent
open Descent

theorem OMA.solution : type_of% @OMA.S_mo_320766.main := by
  refine ⟨?_,?_,?_,?_,Descent.pack ℝ,gal,exampleTwo gal rfl⟩
  · intro M K n f
    exact art K M.one M.mul M.one_mul M.mul_one n (fun i => (f i).toFun)
      (fun i => (f i).map_one) (fun i => (f i).map_mul)
  · intro k E A n f
    exact art E.K A.one A.mul A.one_mul (fun x => (A.mul_comm _ _).trans (A.one_mul x))
      n (fun i => (f i).toFun) (fun i => (f i).map_one) (fun i => (f i).map_mul)
  · intro k E S
    obtain ⟨t,h⟩ := coords E S
    let e := Equiv.ofBijective t (classify E S.alg t h)
    have H : Function.Bijective (evalComparison E S.alg) := by
      constructor
      · intro x y he
        exact h.1 (funext fun j => congrFun he (t j))
      · intro f
        obtain ⟨x,hx⟩ := h.2 (f ∘ t)
        refine ⟨x, funext fun i => ?_⟩
        obtain ⟨j,rfl⟩ := e.surjective i
        exact congrFun hx j
    exact ⟨⟨t,e.symm,e.symm_apply_apply,e.apply_symm_apply⟩,
      ⟨fun _ _ h' => H.1 h',H.2⟩,action E S.alg,fun C => natural E S.alg C.alg,recon E S.alg H⟩
  · intro k E X
    have H := desc E X
    have T := classify E (B E X) (atX E X) H
    exact ⟨⟨fun _ _ h' => H.1 h',H.2⟩,split E (B E X) (atX E X) H,
      ⟨atX E X,fun _ _ => rfl,⟨fun _ _ h' => T.1 h',T.2⟩,eqv E X⟩⟩
