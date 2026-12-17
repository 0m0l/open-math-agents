import OMAStatements.S_mo_187683
import Mathlib

-- Problem: mo-187683
-- Upstream: https://mathoverflow.net/questions/187683
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux187683
open OMA.S_mo_187683

variable {K : FieldData}

theorem hom_ext {W V : Vec K} {S₁ S₂ : VecSpan W V} (f g : VecSpanHom S₁ S₂)
    (h : ∀ x, f.map.toFun x = g.map.toFun x) : f = g := by
  cases f with
  | mk fm fl fr =>
  cases g with
  | mk gm gl gr =>
  cases fm with
  | mk ft _ _ =>
  cases gm with
  | mk gt _ _ =>
  have : ft = gt := funext h
  subst this
  rfl

theorem add_left_cancel' (V : Vec K) (x y z : V.Carrier) (h : V.add x y = V.add x z) : y = z := by
  have := congrArg (V.add (V.neg x)) h
  rw [← V.add_assoc, ← V.add_assoc, V.add_comm (V.neg x) x, V.add_neg, V.zero_add, V.zero_add] at this
  exact this

theorem map_zero {V W : Vec K} (f : LinMap V W) : f.toFun V.zero = W.zero := by
  have h := f.map_add V.zero V.zero
  rw [V.zero_add] at h
  exact add_left_cancel' W (f.toFun V.zero) _ _ (by rw [W.add_zero]; exact h.symm)

theorem eq_of_add_neg (V : Vec K) (x y : V.Carrier) (h : V.add x (V.neg y) = V.zero) : x = y :=
  calc x = V.add x V.zero := (V.add_zero x).symm
   _ = V.add x (V.add (V.neg y) y) := by rw [V.add_comm (V.neg y) y, V.add_neg]
   _ = V.add (V.add x (V.neg y)) y := (V.add_assoc _ _ _).symm
   _ = y := by rw [h, V.zero_add]

theorem map_neg {V W : Vec K} (f : LinMap V W) (x : V.Carrier) :
    f.toFun (V.neg x) = W.neg (f.toFun x) := by
  apply add_left_cancel' W (f.toFun x)
  rw [← f.map_add, V.add_neg, W.add_neg, map_zero]

theorem smul_zero (V : Vec K) (a : K.Carrier) : V.smul a V.zero = V.zero := by
  have h := V.smul_add a V.zero V.zero
  rw [V.zero_add] at h
  exact add_left_cancel' V (V.smul a V.zero) _ _ (by rw [V.add_zero]; exact h.symm)

def Kvec (K : FieldData) : Vec K where
  Carrier := K.Carrier
  zero := K.zero
  add := K.add
  neg := K.neg
  smul := K.mul
  add_assoc := K.add_assoc
  zero_add := K.zero_add
  add_zero := K.add_zero
  add_neg := K.add_neg
  add_comm := K.add_comm
  smul_add := K.left_distrib
  add_smul a b x := by rw [K.mul_comm, K.left_distrib, K.mul_comm x a, K.mul_comm x b]
  mul_smul := K.mul_assoc
  one_smul := K.one_mul

theorem mul_eq_zero' (K : FieldData) (a b : K.Carrier) (h : K.mul a b = K.zero) (hb : b ≠ K.zero) :
    a = K.zero :=
  calc a = K.mul a K.one := (K.mul_one a).symm
   _ = K.mul a (K.mul b (K.inv b)) := by rw [K.mul_inv_cancel b hb]
   _ = K.mul (K.mul a b) (K.inv b) := (K.mul_assoc _ _ _).symm
   _ = K.zero := by rw [h, K.mul_comm]; exact smul_zero (Kvec K) _

def prodVec (U V : Vec K) : Vec K where
  Carrier := U.Carrier × V.Carrier
  zero := (U.zero, V.zero)
  add x y := (U.add x.1 y.1, V.add x.2 y.2)
  neg x := (U.neg x.1, V.neg x.2)
  smul a x := (U.smul a x.1, V.smul a x.2)
  add_assoc _ _ _ := Prod.ext (U.add_assoc _ _ _) (V.add_assoc _ _ _)
  zero_add _ := Prod.ext (U.zero_add _) (V.zero_add _)
  add_zero _ := Prod.ext (U.add_zero _) (V.add_zero _)
  add_neg _ := Prod.ext (U.add_neg _) (V.add_neg _)
  add_comm _ _ := Prod.ext (U.add_comm _ _) (V.add_comm _ _)
  smul_add _ _ _ := Prod.ext (U.smul_add _ _ _) (V.smul_add _ _ _)
  add_smul _ _ _ := Prod.ext (U.add_smul _ _ _) (V.add_smul _ _ _)
  mul_smul _ _ _ := Prod.ext (U.mul_smul _ _ _) (V.mul_smul _ _ _)
  one_smul _ := Prod.ext (U.one_smul _) (V.one_smul _)

def subVec (U : Vec K) (p : U.Carrier → Prop) (h0 : p U.zero)
    (hadd : ∀ x y, p x → p y → p (U.add x y)) (hneg : ∀ x, p x → p (U.neg x))
    (hsmul : ∀ a x, p x → p (U.smul a x)) : Vec K where
  Carrier := {x // p x}
  zero := ⟨U.zero, h0⟩
  add x y := ⟨U.add x.1 y.1, hadd _ _ x.2 y.2⟩
  neg x := ⟨U.neg x.1, hneg _ x.2⟩
  smul a x := ⟨U.smul a x.1, hsmul a _ x.2⟩
  add_assoc _ _ _ := Subtype.ext (U.add_assoc _ _ _)
  zero_add _ := Subtype.ext (U.zero_add _)
  add_zero _ := Subtype.ext (U.add_zero _)
  add_neg _ := Subtype.ext (U.add_neg _)
  add_comm _ _ := Subtype.ext (U.add_comm _ _)
  smul_add _ _ _ := Subtype.ext (U.smul_add _ _ _)
  add_smul _ _ _ := Subtype.ext (U.add_smul _ _ _)
  mul_smul _ _ _ := Subtype.ext (U.mul_smul _ _ _)
  one_smul _ := Subtype.ext (U.one_smul _)

def zeroMap (U V : Vec K) : LinMap U V where
  toFun _ := V.zero
  map_add _ _ := (V.add_zero _).symm
  map_smul a _ := (smul_zero V a).symm

def kS (V : Vec K) : VecSpan (zeroVec K) V := ⟨Kvec K, zeroMap _ _, zeroMap _ _⟩
def zS (V : Vec K) : VecSpan (zeroVec K) V := ⟨zeroVec K, zeroMap _ _, zeroMap _ _⟩

def zeroHom {V : Vec K} {S₁ S₂ : VecSpan (zeroVec K) V} (h : ∀ x, S₁.right.toFun x = V.zero) :
    VecSpanHom S₁ S₂ where
  map := zeroMap _ _
  comm_left _ := rfl
  comm_right x := by rw [h x]; exact map_zero S₂.right

def smulHom {P : Vec K} (A : VecSpan (zeroVec K) P) (v : A.apex.Carrier)
    (hv : A.right.toFun v = P.zero) : VecSpanHom (kS P) A where
  map :=
    { toFun := fun c => A.apex.smul c v
      map_add := fun a b => A.apex.add_smul a b v
      map_smul := fun a b => A.apex.mul_smul a b v }
  comm_left _ := rfl
  comm_right c := (A.right.map_smul c v).trans ((congrArg (P.smul c) hv).trans (smul_zero P c))

theorem key {P : Vec K} (A : VecSpan (zeroVec K) P)
    (hs : ∀ h1 h2 : VecSpanHom (kS P) A, h1 = h2) (f1 f2 : VecSpanHom A A) : f1 = f2 := by
  apply hom_ext; intro x
  apply eq_of_add_neg
  have hr : A.right.toFun (A.apex.add (f1.map.toFun x) (A.apex.neg (f2.map.toFun x))) = P.zero := by
    rw [A.right.map_add, map_neg, f1.comm_right, f2.comm_right, P.add_neg]
  have := hs (smulHom A _ hr) (smulHom A A.apex.zero (map_zero _))
  have h2 : A.apex.smul K.one _ = A.apex.smul K.one A.apex.zero :=
    congrArg (fun h => h.map.toFun K.one) this
  rw [A.apex.one_smul, A.apex.one_smul] at h2
  exact h2

theorem part1 (K : FieldData) (T : Vec K) (E : CatEquiv (spanHomCat (zeroVec K) T) unitCat) :
    False := by
  have e : VecSpanHom.id (kS T) = zeroHom (fun _ => rfl) :=
    (E.homEquiv (kS T) (kS T)).injective rfl
  exact K.zero_ne_one (congrArg (fun h => h.map.toFun K.one) e).symm

abbrev CC (P : Vec K) : SmallCat := spanHomCat (zeroVec K) P
abbrev DD (V₁ V₂ : Vec K) : SmallCat := prodCat (CC V₁) (CC V₂)

theorem part2 (K : FieldData) (V₁ V₂ P : Vec K) (E : CatEquiv (CC P) (DD V₁ V₂)) : False := by
  have Finj : ∀ {A B : VecSpan (zeroVec K) P} (a b : VecSpanHom A B),
      E.F.map a = E.F.map b → a = b := by
    intro A B a b h
    apply (E.homEquiv A B).injective
    exact (E.homEquiv_toFun a).trans (h.trans (E.homEquiv_toFun b).symm)
  have fin : ∀ X : (DD V₁ V₂).Obj, (∀ a b : (DD V₁ V₂).Hom (E.F.obj (kS P)) X, a = b) →
      (∀ a b : (DD V₁ V₂).Hom X X, a = b) := by
    intro X hsub a b
    obtain ⟨u, v, huv, hvu⟩ := E.counit_iso X
    have h1 : ∀ h1 h2 : VecSpanHom (kS P) (E.G.obj X), h1 = h2 := by
      intro h1 h2
      apply Finj
      have e := hsub ((DD V₁ V₂).comp u (E.F.map h1)) ((DD V₁ V₂).comp u (E.F.map h2))
      have e2 := congrArg ((DD V₁ V₂).comp v) e
      rw [← (DD V₁ V₂).assoc, ← (DD V₁ V₂).assoc, hvu, (DD V₁ V₂).id_comp,
        (DD V₁ V₂).id_comp] at e2
      exact e2
    have h2 := key (E.G.obj X) h1 (E.G.map a) (E.G.map b)
    apply (E.invHomEquiv X X).injective
    exact (E.invHomEquiv_toFun a).trans (h2.trans (E.invHomEquiv_toFun b).symm)
  have hUW : (∀ x, (E.F.obj (kS P)).1.right.toFun x = V₁.zero) ∧
      (∀ x, (E.F.obj (kS P)).2.right.toFun x = V₂.zero) := by
    obtain ⟨u, v, -, -⟩ := E.counit_iso (zS V₁, zS V₂)
    let j : VecSpanHom (kS P) (E.G.obj (zS V₁, zS V₂)) := zeroHom (fun _ => rfl)
    let t := (DD V₁ V₂).comp u (E.F.map j)
    exact ⟨fun x => (t.1.comm_right x).symm, fun x => (t.2.comm_right x).symm⟩
  obtain ⟨hU, hW⟩ := hUW
  let k : VecSpan (zeroVec K) P := kS P
  let p : (DD V₁ V₂).Hom (E.F.obj k) (E.F.obj k) := (VecSpanHom.id _, zeroHom hW)
  let q : (DD V₁ V₂).Hom (E.F.obj k) (E.F.obj k) := (zeroHom hU, VecSpanHom.id _)
  let z : (DD V₁ V₂).Hom (E.F.obj k) (E.F.obj k) := (zeroHom hU, zeroHom hW)
  let p' : VecSpanHom k k := (E.homEquiv k k).symm p
  let q' : VecSpanHom k k := (E.homEquiv k k).symm q
  let z' : VecSpanHom k k := (E.homEquiv k k).symm z
  have hp : E.F.map p' = p := (E.homEquiv_toFun p').symm.trans ((E.homEquiv k k).apply_symm_apply p)
  have hq : E.F.map q' = q := (E.homEquiv_toFun q').symm.trans ((E.homEquiv k k).apply_symm_apply q)
  have hz : E.F.map z' = z := (E.homEquiv_toFun z').symm.trans ((E.homEquiv k k).apply_symm_apply z)
  let zk : VecSpanHom k k := zeroHom (fun _ => rfl)
  have hz0 : ∀ x, z'.map.toFun x = K.zero := by
    have e : VecSpanHom.comp z' zk = z' := by
      apply Finj
      refine (E.F.map_comp z' zk).trans ?_
      rw [hz]; rfl
    intro x
    have := congrArg (fun h => h.map.toFun x) e
    exact this.symm.trans (map_zero z'.map)
  have hpq : ∀ x, p'.map.toFun (q'.map.toFun x) = K.zero := by
    have e : VecSpanHom.comp p' q' = z' := by
      apply Finj
      refine (E.F.map_comp p' q').trans ?_
      rw [hp, hq, hz]; rfl
    intro x; exact (congrArg (fun h => h.map.toFun x) e).trans (hz0 x)
  have hqp : ∀ x, q'.map.toFun (p'.map.toFun x) = K.zero := by
    have e : VecSpanHom.comp q' p' = z' := by
      apply Finj
      refine (E.F.map_comp q' p').trans ?_
      rw [hp, hq, hz]; rfl
    intro x; exact (congrArg (fun h => h.map.toFun x) e).trans (hz0 x)
  have lin : ∀ (h : VecSpanHom k k) x, h.map.toFun x = K.mul x (h.map.toFun K.one) := by
    intro h x
    have := h.map.map_smul x K.one
    refine Eq.trans ?_ this
    exact congrArg h.map.toFun (K.mul_one x).symm
  have h0 := hpq K.one
  rw [lin p'] at h0
  by_cases hc : p'.map.toFun K.one = K.zero
  · have e : p' = z' := hom_ext _ _ (fun x => by
      rw [hz0, lin p' x, hc]; exact smul_zero (Kvec K) x)
    have e2 : p = z := hp.symm.trans ((congrArg (fun h => E.F.map h) e).trans hz)
    have hU0 : ∀ x : (E.F.obj k).1.apex.Carrier, x = (E.F.obj k).1.apex.zero :=
      fun x => congrArg (fun h => h.1.map.toFun x) e2
    have := fin (kS V₁, zS V₂) (by
      intro a b
      apply Prod.ext
      · apply hom_ext; intro x
        rw [hU0 x, map_zero a.1.map, map_zero b.1.map]
      · apply hom_ext; intro x; rfl)
      (VecSpanHom.id _, VecSpanHom.id _) (zeroHom (fun _ => rfl), VecSpanHom.id _)
    exact K.zero_ne_one (congrArg (fun h => h.1.map.toFun K.one) this).symm
  · have hd : q'.map.toFun K.one = K.zero := mul_eq_zero' K _ _ h0 hc
    have e : q' = z' := hom_ext _ _ (fun x => by
      rw [hz0, lin q' x, hd]; exact smul_zero (Kvec K) x)
    have e2 : q = z := hq.symm.trans ((congrArg (fun h => E.F.map h) e).trans hz)
    have hW0 : ∀ x : (E.F.obj k).2.apex.Carrier, x = (E.F.obj k).2.apex.zero :=
      fun x => congrArg (fun h => h.2.map.toFun x) e2
    have := fin (zS V₁, kS V₂) (by
      intro a b
      apply Prod.ext
      · apply hom_ext; intro x; rfl
      · apply hom_ext; intro x
        rw [hW0 x, map_zero a.2.map, map_zero b.2.map])
      (VecSpanHom.id _, VecSpanHom.id _) (VecSpanHom.id _, zeroHom (fun _ => rfl))
    exact K.zero_ne_one (congrArg (fun h => h.2.map.toFun K.one) this).symm

def termSpan (W V : Vec K) : VecSpan W V where
  apex := prodVec W V
  left := ⟨fun p => p.1, fun _ _ => rfl, fun _ _ => rfl⟩
  right := ⟨fun p => p.2, fun _ _ => rfl, fun _ _ => rfl⟩

def pbVec {W V : Vec K} (S₁ S₂ : VecSpan W V) : Vec K :=
  subVec (prodVec S₁.apex S₂.apex)
    (fun p => S₁.left.toFun p.1 = S₂.left.toFun p.2 ∧ S₁.right.toFun p.1 = S₂.right.toFun p.2)
    ⟨(map_zero _).trans (map_zero _).symm, (map_zero _).trans (map_zero _).symm⟩
    (fun x y hx hy => by
      constructor
      · show S₁.left.toFun (S₁.apex.add x.1 y.1) = S₂.left.toFun (S₂.apex.add x.2 y.2)
        rw [S₁.left.map_add, S₂.left.map_add, hx.1, hy.1]
      · show S₁.right.toFun (S₁.apex.add x.1 y.1) = S₂.right.toFun (S₂.apex.add x.2 y.2)
        rw [S₁.right.map_add, S₂.right.map_add, hx.2, hy.2])
    (fun x hx => by
      constructor
      · show S₁.left.toFun (S₁.apex.neg x.1) = S₂.left.toFun (S₂.apex.neg x.2)
        rw [map_neg, map_neg, hx.1]
      · show S₁.right.toFun (S₁.apex.neg x.1) = S₂.right.toFun (S₂.apex.neg x.2)
        rw [map_neg, map_neg, hx.2])
    (fun a x hx => by
      constructor
      · show S₁.left.toFun (S₁.apex.smul a x.1) = S₂.left.toFun (S₂.apex.smul a x.2)
        rw [S₁.left.map_smul, S₂.left.map_smul, hx.1]
      · show S₁.right.toFun (S₁.apex.smul a x.1) = S₂.right.toFun (S₂.apex.smul a x.2)
        rw [S₁.right.map_smul, S₂.right.map_smul, hx.2])

def pbSpan {W V : Vec K} (S₁ S₂ : VecSpan W V) : VecSpan W V where
  apex := pbVec S₁ S₂
  left := ⟨fun p => S₁.left.toFun p.1.1, fun x y => S₁.left.map_add x.1.1 y.1.1,
    fun a x => S₁.left.map_smul a x.1.1⟩
  right := ⟨fun p => S₁.right.toFun p.1.1, fun x y => S₁.right.map_add x.1.1 y.1.1,
    fun a x => S₁.right.map_smul a x.1.1⟩

def eqVec {W V : Vec K} {S₁ S₂ : VecSpan W V} (f g : VecSpanHom S₁ S₂) : Vec K :=
  subVec S₁.apex (fun x => f.map.toFun x = g.map.toFun x)
    ((map_zero _).trans (map_zero _).symm)
    (fun x y hx hy => by rw [f.map.map_add, g.map.map_add, hx, hy])
    (fun x hx => by rw [map_neg, map_neg, hx])
    (fun a x hx => by rw [f.map.map_smul, g.map.map_smul, hx])

def eqSpan {W V : Vec K} {S₁ S₂ : VecSpan W V} (f g : VecSpanHom S₁ S₂) : VecSpan W V where
  apex := eqVec f g
  left := ⟨fun p => S₁.left.toFun p.1, fun x y => S₁.left.map_add x.1 y.1,
    fun a x => S₁.left.map_smul a x.1⟩
  right := ⟨fun p => S₁.right.toFun p.1, fun x y => S₁.right.map_add x.1 y.1,
    fun a x => S₁.right.map_smul a x.1⟩

theorem part3 (K : FieldData) (W V : Vec K) :
      (∃ T : VecSpan W V, ∀ S : VecSpan W V, ∃ f : VecSpanHom S T, ∀ g, g = f) ∧
      (∀ S₁ S₂ : VecSpan W V, ∃ (P : VecSpan W V) (π₁ : VecSpanHom P S₁) (π₂ : VecSpanHom P S₂),
        ∀ (X : VecSpan W V) (f₁ : VecSpanHom X S₁) (f₂ : VecSpanHom X S₂),
          ∃ u : VecSpanHom X P,
            VecSpanHom.comp π₁ u = f₁ ∧ VecSpanHom.comp π₂ u = f₂ ∧
            ∀ u', VecSpanHom.comp π₁ u' = f₁ → VecSpanHom.comp π₂ u' = f₂ → u' = u) ∧
      (∀ (S₁ S₂ : VecSpan W V) (f g : VecSpanHom S₁ S₂),
        ∃ (E : VecSpan W V) (e : VecSpanHom E S₁),
          VecSpanHom.comp f e = VecSpanHom.comp g e ∧
          ∀ (X : VecSpan W V) (h : VecSpanHom X S₁),
            VecSpanHom.comp f h = VecSpanHom.comp g h →
            ∃ u : VecSpanHom X E, VecSpanHom.comp e u = h ∧
              ∀ u', VecSpanHom.comp e u' = h → u' = u) := by
  refine ⟨⟨termSpan W V, fun S => ⟨⟨⟨fun x => (S.left.toFun x, S.right.toFun x),
      fun x y => Prod.ext (S.left.map_add x y) (S.right.map_add x y),
      fun a x => Prod.ext (S.left.map_smul a x) (S.right.map_smul a x)⟩,
      fun _ => rfl, fun _ => rfl⟩, fun g => hom_ext _ _ (fun x =>
        Prod.ext (g.comm_left x) (g.comm_right x))⟩⟩, ?_, ?_⟩
  · intro S₁ S₂
    refine ⟨pbSpan S₁ S₂, ⟨⟨fun p => p.1.1, fun _ _ => rfl, fun _ _ => rfl⟩, fun _ => rfl,
      fun _ => rfl⟩, ⟨⟨fun p => p.1.2, fun _ _ => rfl, fun _ _ => rfl⟩, fun p => p.2.1.symm,
      fun p => p.2.2.symm⟩, ?_⟩
    intro X f₁ f₂
    refine ⟨⟨⟨fun x => ⟨(f₁.map.toFun x, f₂.map.toFun x),
      (f₁.comm_left x).trans (f₂.comm_left x).symm,
      (f₁.comm_right x).trans (f₂.comm_right x).symm⟩,
      fun x y => Subtype.ext (Prod.ext (f₁.map.map_add x y) (f₂.map.map_add x y)),
      fun a x => Subtype.ext (Prod.ext (f₁.map.map_smul a x) (f₂.map.map_smul a x))⟩,
      fun x => f₁.comm_left x, fun x => f₁.comm_right x⟩, rfl, rfl, ?_⟩
    intro u' h1 h2
    apply hom_ext; intro x
    exact Subtype.ext (Prod.ext (congrArg (fun h => h.map.toFun x) h1)
      (congrArg (fun h => h.map.toFun x) h2))
  · intro S₁ S₂ f g
    refine ⟨eqSpan f g, ⟨⟨fun p => p.1, fun _ _ => rfl, fun _ _ => rfl⟩, fun _ => rfl,
      fun _ => rfl⟩, hom_ext _ _ (fun x => x.2), ?_⟩
    intro X h hh
    refine ⟨⟨⟨fun x => ⟨h.map.toFun x, congrArg (fun k => k.map.toFun x) hh⟩,
      fun x y => Subtype.ext (h.map.map_add x y),
      fun a x => Subtype.ext (h.map.map_smul a x)⟩,
      fun x => h.comm_left x, fun x => h.comm_right x⟩, rfl, ?_⟩
    intro u' h1
    apply hom_ext; intro x
    exact Subtype.ext (congrArg (fun k => k.map.toFun x) h1)

end OMA.Aux187683

theorem OMA.solution : type_of% @OMA.S_mo_187683.main :=
  ⟨fun K T => ⟨OMA.Aux187683.part1 K T⟩, fun K V₁ V₂ P => ⟨OMA.Aux187683.part2 K V₁ V₂ P⟩,
    OMA.Aux187683.part3⟩
