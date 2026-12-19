import Mathlib.Init

/-!
# MathOverflow 260687: Why doesn't Hartshorne use Proposition II.5.6 to prove Theorem III.3.5?

## Mathematical Context

Hartshorne's Theorem III.3.5 asserts that on a Noetherian affine scheme $X = \operatorname{Spec} R$,
$H^i(X, \mathcal{F}) = 0$ for all quasi-coherent sheaves $\mathcal{F}$ and all $i > 0$,
and Remark III.3.5.1 cites EGA for the non-Noetherian case. The question asks why one cannot
simply combine exactness of global sections on short exact sequences
$0 \to F_1 \to F_2 \to F_3 \to 0$ (with $F_1$ quasi-coherent) with embedding $F_1$ into an
injective quasi-coherent sheaf $F_2$ and inducting on $i$ via the long exact sequence.

## Formalization Summary (4 Parts, First-Principles over `Mathlib.Init`)

1. **Part 1 (Degree-1 Vanishing Works Unconditionally)**:
   In any cohomological $\delta$-functor framework $(\mathcal{A}, \mathcal{Q}, H^\bullet)$ where
   every $F_1 \in \mathcal{Q}$ embeds into an $H^1$-acyclic object $F_2 \in \mathcal{A}$ (not
   required to lie in $\mathcal{Q}$), exactness of $H^0 = \Gamma(X, -)$ on every short exact
   sequence $0 \to F_1 \to F_2 \to F_3 \to 0$ in $\mathcal{A}$ with $F_1 \in \mathcal{Q}$
   unconditionally forces $H^1(F_1) = 0$ for all $F_1 \in \mathcal{Q}$.

2. **Part 2 (Noetherian / $\mathcal{Q}$-Acyclic Induction Succeeds)**:
   If additionally every $F_1 \in \mathcal{Q}$ embeds into an object $F_2 \in \mathcal{Q}$ that is
   already $\Gamma$-acyclic ($H^i(F_2) = 0$ for all $i \ge 1$) with cokernel $F_3 \in \mathcal{Q}$
   (as happens on a Noetherian affine scheme via flasque sheaves $\widetilde{I}$ of injective
   $R$-modules), then dimension-shifting induction succeeds and yields $H^i(F_1) = 0$ for all
   $i \ge 1$ and all $F_1 \in \mathcal{Q}$.

3. **Part 3 (Why the Inductive Inference Fails Without $\Gamma$-Acyclicity of $\mathcal{Q}$-Injectives)**:
   In the concrete abelian category $\mathcal{A} = \operatorname{rep}_{\mathbb{F}_2}(0 \to 1 \to 2 / \beta\alpha)$
   with full abelian subcategory $\mathcal{Q} = \{V \in \mathcal{A} \mid V_0 = V_1 = 0\}$ and
   left-exact functor $\Gamma(V) = \ker(\alpha_V : V_0 \to V_1)$:
   - every object of $\mathcal{Q}$ is injective in $\mathcal{Q}$;
   - $\Gamma$ is exact on every short exact sequence $0 \to F_1 \to F_2 \to F_3 \to 0$ in
     $\mathcal{A}$ with $F_1 \in \mathcal{Q}$;
   - yet the simple object $S_2 \in \mathcal{Q}$ has an explicit injective resolution
     $0 \to S_2 \to I_2 \to I_1 \to I_0 \to 0$ in $\mathcal{A}$ (with $I_0, I_1, I_2$ proved
     injective in $\mathcal{A}$) whose $\Gamma$-cochain complex
     $\Gamma(I_2) \xrightarrow{\Gamma(d_0)} \Gamma(I_1) \xrightarrow{\Gamma(d_1)} \Gamma(I_0) \to 0$
     satisfies $H^0 = H^1 = 0$ and $H^2 \ne 0$, while $I_2 \notin \mathcal{Q}$ and its cokernel
     $S_1 \notin \mathcal{Q}$ has injective resolution $0 \to S_1 \to I_1 \to I_0 \to 0$ with
     $H^1(\Gamma(I_1 \to I_0 \to 0)) \ne 0$.

4. **Part 4 (How Non-Noetherian Vanishing Is Actually Proved: Čech Acyclicity on $\operatorname{Spec} R$)**:
   For an arbitrary commutative ring $R$ (no Noetherian assumption), any $R$-module $M$, and any
   finite affine open cover $D(f_0), \dots, D(f_{r-1})$ of $\operatorname{Spec} R$ (meaning
   $\sum_i c_i f_i = 1$), the canonical augmented Čech complex
   $0 \to M \to \check{C}^0 \to \check{C}^1 \to \check{C}^2 \to \cdots$
   (with exact pointwise localization group law and alternating Čech differential)
   is exact in every degree: $\varepsilon : M \to \check{C}^0$ is injective with image $\ker(d^0)$,
   $d^{p+1} \circ d^p = 0$, and $\check{H}^p(\mathfrak{U}, \widetilde{M}) = 0$ for all $p \ge 1$.
-/

namespace OMA.S_mo_260687

/-! ## Section 1: Abelian Groups, Homomorphisms & Cochain Complexes -/

structure AbGrp where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a

structure AbHom (A B : AbGrp) where
  toFun : A.Carrier → B.Carrier
  map_add : ∀ x y, toFun (A.add x y) = B.add (toFun x) (toFun y)

def IsTrivialAb (A : AbGrp) : Prop :=
  ∀ x : A.Carrier, x = A.zero

def IsExactAt {A B C : AbGrp} (f : AbHom A B) (g : AbHom B C) : Prop :=
  ∀ y : B.Carrier, g.toFun y = C.zero ↔ ∃ x : A.Carrier, f.toFun x = y

def IsShortExact {A B C : AbGrp} (f : AbHom A B) (g : AbHom B C) : Prop :=
  (∀ x : A.Carrier, f.toFun x = B.zero → x = A.zero) ∧
  IsExactAt f g ∧
  (∀ z : C.Carrier, ∃ y : B.Carrier, g.toFun y = z)

def abFinSum (A : AbGrp) : {n : Nat} → (Fin n → A.Carrier) → A.Carrier
  | 0, _ => A.zero
  | n + 1, f => A.add (abFinSum A (fun i : Fin n => f i.castSucc)) (f (Fin.last n))

def abAltSign (A : AbGrp) (j : Nat) (x : A.Carrier) : A.Carrier :=
  if j % 2 = 0 then x else A.neg x

structure CochainComplex where
  obj : Nat → AbGrp
  diff : ∀ n : Nat, AbHom (obj n) (obj (n + 1))
  d_comp_d : ∀ (n : Nat) (x : (obj n).Carrier),
    (diff (n + 1)).toFun ((diff n).toFun x) = (obj (n + 2)).zero

def CohomVanishes (C : CochainComplex) (n : Nat) : Prop :=
  match n with
  | 0 => ∀ x : (C.obj 0).Carrier, (C.diff 0).toFun x = (C.obj 1).zero → x = (C.obj 0).zero
  | k + 1 =>
      ∀ x : (C.obj (k + 1)).Carrier,
        (C.diff (k + 1)).toFun x = (C.obj (k + 2)).zero →
        ∃ y : (C.obj k).Carrier, (C.diff k).toFun y = x

/-! ## Section 2: Abstract Cohomological Delta-Functor Setup (Parts 1 & 2) -/

structure CohomTheory where
  Obj : Type
  SES : Obj → Obj → Obj → Prop
  H : Nat → Obj → AbGrp
  mapF : ∀ {F1 F2 F3 : Obj}, SES F1 F2 F3 → ∀ n : Nat, AbHom (H n F1) (H n F2)
  mapG : ∀ {F1 F2 F3 : Obj}, SES F1 F2 F3 → ∀ n : Nat, AbHom (H n F2) (H n F3)
  delta : ∀ {F1 F2 F3 : Obj}, SES F1 F2 F3 → ∀ n : Nat, AbHom (H n F3) (H (n + 1) F1)
  exact_at_F2 : ∀ {F1 F2 F3 : Obj} (s : SES F1 F2 F3) (n : Nat),
    IsExactAt (mapF s n) (mapG s n)
  exact_at_F3 : ∀ {F1 F2 F3 : Obj} (s : SES F1 F2 F3) (n : Nat),
    IsExactAt (mapG s n) (delta s n)
  exact_at_F1 : ∀ {F1 F2 F3 : Obj} (s : SES F1 F2 F3) (n : Nat),
    IsExactAt (delta s n) (mapF s (n + 1))
  mapF_zero_inj : ∀ {F1 F2 F3 : Obj} (s : SES F1 F2 F3) (x : (H 0 F1).Carrier),
    (mapF s 0).toFun x = (H 0 F2).zero → x = (H 0 F1).zero

/-- The two hypotheses for the first degree argument. Membership denotes a class
of objects in a cohomology theory. The middle object can lie outside this class. -/
structure DegreeOneClass (T : CohomTheory) where
  IsMember : T.Obj → Prop
  exactSections : ∀ {F1 F2 F3 : T.Obj} (s : T.SES F1 F2 F3), IsMember F1 →
    IsShortExact (T.mapF s 0) (T.mapG s 0)
  embed : ∀ F1 : T.Obj, IsMember F1 →
    ∃ (F2 F3 : T.Obj), T.SES F1 F2 F3 ∧ IsTrivialAb (T.H 1 F2)

/-- Dimension shifting requires the cokernel to stay in the class so that the
induction hypothesis applies. Exactness here is required only within the class. -/
structure AcyclicResolutionClass (T : CohomTheory) where
  IsMember : T.Obj → Prop
  exactSections : ∀ {F1 F2 F3 : T.Obj} (s : T.SES F1 F2 F3),
    IsMember F1 → IsMember F2 → IsMember F3 → IsShortExact (T.mapF s 0) (T.mapG s 0)
  embed : ∀ F1 : T.Obj, IsMember F1 →
    ∃ (F2 F3 : T.Obj), IsMember F2 ∧ IsMember F3 ∧ T.SES F1 F2 F3 ∧
      ∀ i : Nat, IsTrivialAb (T.H (i + 1) F2)

/-! ## Section 3: Concrete Category `rep_{F_2}(0 -> 1 -> 2 / beta*alpha)` (Part 3) -/

def F2Vec (n : Nat) : AbGrp where
  Carrier := Fin n → Bool
  zero := fun _ => false
  add u v := fun i => xor (u i) (v i)
  neg u := u
  add_assoc u v w := funext fun i => by dsimp only; cases u i <;> cases v i <;> cases w i <;> rfl
  zero_add u := funext fun i => by dsimp only; cases u i <;> rfl
  add_left_neg u := funext fun i => by cases u i <;> rfl
  add_comm u v := funext fun i => by cases u i <;> cases v i <;> rfl

structure RepA3 where
  d0 : Nat
  d1 : Nat
  d2 : Nat
  alpha : AbHom (F2Vec d0) (F2Vec d1)
  beta : AbHom (F2Vec d1) (F2Vec d2)
  comp_zero : ∀ x : (F2Vec d0).Carrier, beta.toFun (alpha.toFun x) = (F2Vec d2).zero

structure RepA3Hom (U V : RepA3) where
  f0 : AbHom (F2Vec U.d0) (F2Vec V.d0)
  f1 : AbHom (F2Vec U.d1) (F2Vec V.d1)
  f2 : AbHom (F2Vec U.d2) (F2Vec V.d2)
  comm01 : ∀ x : (F2Vec U.d0).Carrier, f1.toFun (U.alpha.toFun x) = V.alpha.toFun (f0.toFun x)
  comm12 : ∀ y : (F2Vec U.d1).Carrier, f2.toFun (U.beta.toFun y) = V.beta.toFun (f1.toFun y)

def RepA3Hom.IsMono {U V : RepA3} (f : RepA3Hom U V) : Prop :=
  (∀ x, f.f0.toFun x = (F2Vec V.d0).zero → x = (F2Vec U.d0).zero) ∧
  (∀ y, f.f1.toFun y = (F2Vec V.d1).zero → y = (F2Vec U.d1).zero) ∧
  (∀ z, f.f2.toFun z = (F2Vec V.d2).zero → z = (F2Vec U.d2).zero)

def RepA3Hom.IsEpi {U V : RepA3} (f : RepA3Hom U V) : Prop :=
  (∀ x, ∃ u, f.f0.toFun u = x) ∧
  (∀ y, ∃ u, f.f1.toFun u = y) ∧
  (∀ z, ∃ u, f.f2.toFun u = z)

def RepA3SES {F1 F2 F3 : RepA3} (i : RepA3Hom F1 F2) (p : RepA3Hom F2 F3) : Prop :=
  IsShortExact i.f0 p.f0 ∧ IsShortExact i.f1 p.f1 ∧ IsShortExact i.f2 p.f2

def RepA3ExactAt {U V W : RepA3} (f : RepA3Hom U V) (g : RepA3Hom V W) : Prop :=
  IsExactAt f.f0 g.f0 ∧ IsExactAt f.f1 g.f1 ∧ IsExactAt f.f2 g.f2

def IsInjectiveRepA3 (I : RepA3) : Prop :=
  ∀ (U V : RepA3) (i : RepA3Hom U V), i.IsMono →
    ∀ (phi : RepA3Hom U I), ∃ (ext : RepA3Hom V I),
      (∀ x, ext.f0.toFun (i.f0.toFun x) = phi.f0.toFun x) ∧
      (∀ y, ext.f1.toFun (i.f1.toFun y) = phi.f1.toFun y) ∧
      (∀ z, ext.f2.toFun (i.f2.toFun z) = phi.f2.toFun z)

def IsInQ (V : RepA3) : Prop :=
  V.d0 = 0 ∧ V.d1 = 0

def IsInjectiveInQ (I : RepA3) : Prop :=
  IsInQ I ∧
  ∀ (U V : RepA3), IsInQ U → IsInQ V → ∀ (i : RepA3Hom U V), i.IsMono →
    ∀ (phi : RepA3Hom U I), ∃ (ext : RepA3Hom V I),
      (∀ x, ext.f0.toFun (i.f0.toFun x) = phi.f0.toFun x) ∧
      (∀ y, ext.f1.toFun (i.f1.toFun y) = phi.f1.toFun y) ∧
      (∀ z, ext.f2.toFun (i.f2.toFun z) = phi.f2.toFun z)

def gammaObj (V : RepA3) : AbGrp where
  Carrier := { x : (F2Vec V.d0).Carrier // V.alpha.toFun x = (F2Vec V.d1).zero }
  zero := ⟨(F2Vec V.d0).zero, by
    have h := V.alpha.map_add (F2Vec V.d0).zero (F2Vec V.d0).zero
    rw [(F2Vec V.d0).zero_add] at h
    funext i
    have hi := congrFun h i
    dsimp only [F2Vec] at hi ⊢
    rw [Bool.xor_self] at hi
    exact hi⟩
  add a b := ⟨(F2Vec V.d0).add a.val b.val, by
    rw [V.alpha.map_add, a.property, b.property, (F2Vec V.d1).zero_add]⟩
  neg a := a
  add_assoc a b c := Subtype.ext ((F2Vec V.d0).add_assoc a.val b.val c.val)
  zero_add a := Subtype.ext ((F2Vec V.d0).zero_add a.val)
  add_left_neg a := Subtype.ext ((F2Vec V.d0).add_left_neg a.val)
  add_comm a b := Subtype.ext ((F2Vec V.d0).add_comm a.val b.val)

def gammaMap {U V : RepA3} (f : RepA3Hom U V) : AbHom (gammaObj U) (gammaObj V) where
  toFun a := ⟨f.f0.toFun a.val, by
    rw [← f.comm01, a.property]
    have h := f.f1.map_add (F2Vec U.d1).zero (F2Vec U.d1).zero
    rw [(F2Vec U.d1).zero_add] at h
    funext i
    have hi := congrFun h i
    dsimp only [F2Vec] at hi ⊢
    rw [Bool.xor_self] at hi
    exact hi⟩
  map_add a b := Subtype.ext (f.f0.map_add a.val b.val)

def simpleS2 : RepA3 where
  d0 := 0
  d1 := 0
  d2 := 1
  alpha := { toFun := fun _ => fun i => Fin.elim0 i, map_add := fun _ _ => funext fun i => Fin.elim0 i }
  beta := { toFun := fun _ _ => false, map_add := fun _ _ => rfl }
  comp_zero _ := rfl

def simpleS1 : RepA3 where
  d0 := 0
  d1 := 1
  d2 := 0
  alpha := { toFun := fun _ _ => false, map_add := fun _ _ => rfl }
  beta := { toFun := fun _ => fun i => Fin.elim0 i, map_add := fun _ _ => funext fun i => Fin.elim0 i }
  comp_zero _ := funext fun i => Fin.elim0 i

/-! ## Section 4: Non-Noetherian Commutative Rings, Localization & Čech Complex (Part 4) -/

structure CommRing where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

def ringPow (R : CommRing) (a : R.Carrier) : Nat → R.Carrier
  | 0 => R.one
  | n + 1 => R.mul (ringPow R a n) a

def ringFinSum (R : CommRing) : {n : Nat} → (Fin n → R.Carrier) → R.Carrier
  | 0, _ => R.zero
  | n + 1, f => R.add (ringFinSum R (fun i : Fin n => f i.castSucc)) (f (Fin.last n))

def ringFinProd (R : CommRing) : {n : Nat} → (Fin n → R.Carrier) → R.Carrier
  | 0, _ => R.one
  | n + 1, f => R.mul (ringFinProd R (fun i : Fin n => f i.castSucc)) (f (Fin.last n))

structure RMod (R : CommRing) where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : R.Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a
  one_smul : ∀ m, smul R.one m = m
  mul_smul : ∀ a b m, smul (R.mul a b) m = smul a (smul b m)
  smul_add : ∀ a m n, smul a (add m n) = add (smul a m) (smul a n)
  add_smul : ∀ a b m, smul (R.add a b) m = add (smul a m) (smul b m)

def LocRel (R : CommRing) (M : RMod R) (f : R.Carrier) (p q : M.Carrier × Nat) : Prop :=
  ∃ t : Nat,
    M.smul (ringPow R f t)
      (M.add (M.smul (ringPow R f q.2) p.1) (M.neg (M.smul (ringPow R f p.2) q.1))) = M.zero

def LocMod (R : CommRing) (M : RMod R) (f : R.Carrier) : Type :=
  Quot (LocRel R M f)

def locAddRaw (R : CommRing) (M : RMod R) (f : R.Carrier) (p q : M.Carrier × Nat) : M.Carrier × Nat :=
  (M.add (M.smul (ringPow R f q.2) p.1) (M.smul (ringPow R f p.2) q.1), p.2 + q.2)

def skipFin {p : Nat} (j : Fin (p + 2)) (idx : Fin (p + 1)) : Fin (p + 2) :=
  if idx.val < j.val then
    ⟨idx.val, Nat.lt_trans idx.isLt (Nat.lt_succ_self (p + 1))⟩
  else
    ⟨idx.val + 1, Nat.succ_lt_succ idx.isLt⟩

def tupleProd (R : CommRing) {r p : Nat} (f : Fin r → R.Carrier) (tup : Fin (p + 1) → Fin r) : R.Carrier :=
  ringFinProd R (fun k => f (tup k))

def CechCochain (R : CommRing) (M : RMod R) {r : Nat} (f : Fin r → R.Carrier) (p : Nat) : Type :=
  ∀ tup : Fin (p + 1) → Fin r, LocMod R M (tupleProd R f tup)

def cechAug (R : CommRing) (M : RMod R) {r : Nat} (f : Fin r → R.Carrier) (m : M.Carrier) :
    CechCochain R M f 0 :=
  fun tup => Quot.mk (LocRel R M (tupleProd R f tup)) (m, 0)

def IsUnitCover (R : CommRing) {r : Nat} (f : Fin r → R.Carrier) : Prop :=
  ∃ c : Fin r → R.Carrier, ringFinSum R (fun i => R.mul (c i) (f i)) = R.one

/-! ## Section 5: Main Theorem -/

/--
**Main Theorem (MO 260687)**:
Complete resolution of why Hartshorne does not deduce Theorem III.3.5 in the non-Noetherian
case by combining Proposition II.5.6 with dimension-shifting on an injective quasi-coherent
embedding, together with how vanishing IS proved in full generality via Čech cohomology:

1. **(Degree-1 Vanishing Always Holds)**:
   In any `CohomTheory`, if every $F_1 \in \mathcal{Q}$ embeds into an $H^1$-acyclic object
   $F_2$ (not required to lie in $\mathcal{Q}$) and $H^0$ is exact on all short exact sequences
   $0 \to F_1 \to F_2 \to F_3 \to 0$ with $F_1 \in \mathcal{Q}$, then $H^1(F_1) = 0$ for all
   $F_1 \in \mathcal{Q}$.

2. **(Noetherian / $\mathcal{Q}$-Acyclic Induction Succeeds)**:
   If every $F_1 \in \mathcal{Q}$ embeds into an $H^{\ge 1}$-acyclic object $F_2 \in \mathcal{Q}$
   with cokernel $F_3 \in \mathcal{Q}$ and $H^0$ is exact on short exact sequences in $\mathcal{Q}$,
   then $H^i(F_1) = 0$ for all $i \ge 1$ and all $F_1 \in \mathcal{Q}$.

3. **(Obstruction Counterexample in $\operatorname{rep}_{\mathbb{F}_2}(0 \to 1 \to 2 / \beta\alpha)$)**:
   - Every object of $\mathcal{Q}$ is injective in $\mathcal{Q}$;
   - $\Gamma$ is exact on every short exact sequence $0 \to F_1 \to F_2 \to F_3 \to 0$ with
     $F_1 \in \mathcal{Q}$;
   - Yet $S_2 \in \mathcal{Q}$ has an explicit injective resolution
     $0 \to S_2 \to I_2 \to I_1 \to I_0 \to 0$ in $\mathcal{A}$ whose $\Gamma$-complex
     (with differentials $\Gamma(d_0)$ and $\Gamma(d_1)$) has $H^0 = H^1 = 0$ and $H^2 \ne 0$,
     while $I_2 \notin \mathcal{Q}$ and its cokernel $S_1 \notin \mathcal{Q}$ has injective
     resolution $0 \to S_1 \to I_1 \to I_0 \to 0$ whose $\Gamma$-complex has $H^1 \ne 0$.

4. **(Non-Noetherian Affine Vanishing via Exactness of the Canonical Čech Complex)**:
   For any commutative ring $R$ (without Noetherianity), any $R$-module $M$, and any finite
   unit-ideal cover $f : \operatorname{Fin} r \to R$, there exists a Čech cochain complex
   $\check{C}^\bullet$ with underlying spaces `CechCochain R M f p`, exact pointwise
   localization group law, and exact alternating Čech differential
   $(d^p \alpha)(\text{tup}) = \sum_{j=0}^{p+1} (-1)^j \operatorname{res}_j(\alpha(\text{tup} \circ \text{skipFin } j))$,
   such that $\varepsilon = \text{cechAug}$ is injective with image $\ker(d^0)$ and
   $\check{H}^p(\mathfrak{U}, \widetilde{M}) = 0$ for all $p \ge 1$.
-/
theorem main :
    -- Part 1: Degree-1 vanishing holds unconditionally from exactness of H^0
    (∀ (T : CohomTheory) (Q : DegreeOneClass T),
      ∀ F1 : T.Obj, Q.IsMember F1 → IsTrivialAb (T.H 1 F1))
    ∧
    -- Part 2: Full induction works when Q has enough H^(>=1)-acyclic objects
    (∀ (T : CohomTheory) (Q : AcyclicResolutionClass T),
      ∀ (i : Nat) (F1 : T.Obj), Q.IsMember F1 → IsTrivialAb (T.H (i + 1) F1))
    ∧
    -- Part 3: Concrete counterexample showing exactness of Gamma on Q does NOT imply R^2 Gamma(Q) = 0
    ((∀ F : RepA3, IsInQ F → IsInjectiveInQ F) ∧
     (∀ {F1 F2 F3 : RepA3} (i : RepA3Hom F1 F2) (p : RepA3Hom F2 F3),
       RepA3SES i p → IsInQ F1 → IsShortExact (gammaMap i) (gammaMap p)) ∧
     (IsInQ simpleS2 ∧ ¬ IsInQ simpleS1) ∧
     (∃ (I2 I1 I0 : RepA3)
        (eps : RepA3Hom simpleS2 I2) (d0 : RepA3Hom I2 I1) (d1 : RepA3Hom I1 I0)
        (q : RepA3Hom I2 simpleS1) (j1 : RepA3Hom simpleS1 I1),
       IsInjectiveRepA3 I2 ∧ IsInjectiveRepA3 I1 ∧ IsInjectiveRepA3 I0 ∧
       ¬ IsInQ I2 ∧
       eps.IsMono ∧ RepA3ExactAt eps d0 ∧ RepA3ExactAt d0 d1 ∧ d1.IsEpi ∧
       RepA3SES eps q ∧ j1.IsMono ∧ RepA3ExactAt j1 d1 ∧
       (∃ (C : CochainComplex)
          (h0 : C.obj 0 = gammaObj I2) (h1 : C.obj 1 = gammaObj I1) (h2 : C.obj 2 = gammaObj I0),
         (∀ x, h1 ▸ (C.diff 0).toFun (h0.symm ▸ x) = (gammaMap d0).toFun x) ∧
         (∀ y, h2 ▸ (C.diff 1).toFun (h1.symm ▸ y) = (gammaMap d1).toFun y) ∧
         (∀ k : Nat, IsTrivialAb (C.obj (k + 3))) ∧
         CohomVanishes C 0 ∧ CohomVanishes C 1 ∧ ¬ CohomVanishes C 2) ∧
       (∃ (C1 : CochainComplex)
          (h0 : C1.obj 0 = gammaObj I1) (h1 : C1.obj 1 = gammaObj I0),
         (∀ y, h1 ▸ (C1.diff 0).toFun (h0.symm ▸ y) = (gammaMap d1).toFun y) ∧
         (∀ k : Nat, IsTrivialAb (C1.obj (k + 2))) ∧
         CohomVanishes C1 0 ∧ ¬ CohomVanishes C1 1)))
    ∧
    -- Part 4: Non-Noetherian affine vanishing via exactness of the canonical Čech complex
    (∀ (R : CommRing) (M : RMod R) (r : Nat) (f : Fin r → R.Carrier),
      IsUnitCover R f →
      ∃ (C : CochainComplex) (locGrp : ∀ (g : R.Carrier), AbGrp),
        (∀ g : R.Carrier, (locGrp g).Carrier = LocMod R M g) ∧
        (∀ (g : R.Carrier) (eqg : (locGrp g).Carrier = LocMod R M g),
          (eqg ▸ (locGrp g).zero : LocMod R M g) = Quot.mk (LocRel R M g) (M.zero, 0)) ∧
        (∀ (g : R.Carrier) (eqg : (locGrp g).Carrier = LocMod R M g) (m1 m2 : M.Carrier) (k1 k2 : Nat),
          (eqg ▸ (locGrp g).add (eqg.symm ▸ (Quot.mk (LocRel R M g) (m1, k1) : LocMod R M g))
                                (eqg.symm ▸ (Quot.mk (LocRel R M g) (m2, k2) : LocMod R M g)) : LocMod R M g) =
          Quot.mk (LocRel R M g) (locAddRaw R M g (m1, k1) (m2, k2))) ∧
        (∀ p : Nat, (C.obj p).Carrier = CechCochain R M f p) ∧
        (∀ (p : Nat) (eqp : (C.obj p).Carrier = CechCochain R M f p)
           (eqp1 : (C.obj (p + 1)).Carrier = CechCochain R M f (p + 1))
           (alpha : CechCochain R M f p) (tup : Fin (p + 2) → Fin r)
           (eqt : (locGrp (tupleProd R f tup)).Carrier = LocMod R M (tupleProd R f tup))
           (reps : Fin (p + 2) → M.Carrier × Nat),
          (∀ j : Fin (p + 2),
            alpha (fun idx => tup (skipFin j idx)) =
            Quot.mk (LocRel R M (tupleProd R f (fun idx => tup (skipFin j idx)))) (reps j)) →
          (eqp1 ▸ (C.diff p).toFun (eqp.symm ▸ alpha) : CechCochain R M f (p + 1)) tup =
          (eqt ▸ abFinSum (locGrp (tupleProd R f tup))
            (fun j : Fin (p + 2) =>
              abAltSign (locGrp (tupleProd R f tup)) j.val
                (eqt.symm ▸ (Quot.mk (LocRel R M (tupleProd R f tup))
                  (M.smul (ringPow R (f (tup j)) (reps j).2) (reps j).1, (reps j).2) :
                    LocMod R M (tupleProd R f tup)))) : LocMod R M (tupleProd R f tup))) ∧
        (∀ (m1 m2 : M.Carrier),
          cechAug R M f m1 = cechAug R M f m2 → m1 = m2) ∧
        (∀ (alpha : CechCochain R M f 0) (eq0 : (C.obj 0).Carrier = CechCochain R M f 0),
          (C.diff 0).toFun (eq0.symm ▸ alpha) = (C.obj 1).zero ↔
          ∃ m : M.Carrier, cechAug R M f m = alpha) ∧
        (∀ p : Nat, CohomVanishes C (p + 1))) := by
  sorry

end OMA.S_mo_260687
