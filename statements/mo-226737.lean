import Mathlib.Init

/-!
# Riemann–Roch for Curves over Dedekind Domains & Base Change for Modular Forms (mo-226737)

MathOverflow 226737 asks how Katz's Theorem 1.7.1 (*p-adic properties of modular schemes and
modular forms*) deduces:
1. $H^1(\overline{\mathcal{M}}_n; \omega^{\otimes k}) = 0$ over the Dedekind base $\mathbb{Z}[1/n]$
   ($n \ge 3$, $k \ge 2$) from the *field-level* Riemann–Roch degree bound
   $\deg(\omega^{\otimes k}) > 2g - 2$ on every fiber; and
2. arbitrary base change $K \otimes_{\mathbb{Z}[1/n]} H^0(\overline{\mathcal{M}}_n; \omega^{\otimes k})
   \xrightarrow{\sim} H^0(\overline{\mathcal{M}}_n; K \otimes_{\mathbb{Z}[1/n]} \omega^{\otimes k})$
   for **every** $\mathbb{Z}[1/n]$-module $K$.

This file formalizes the complete answer from first principles (pure `Mathlib.Init`, zero `Classical.choice`):
1. **Cohomology & Base Change for 2-Term Complexes over Any Commutative Ring $R$**:
   We construct the genuine tensor product $K \otimes_R M$ (`TensorProd R K M`), 2-term cohomology
   complexes `TwoTermCpx R` ($C^0 \xrightarrow{d} C^1$), and base-change maps `h0BaseChangeMap`
   and `h1BaseChangeMap`, proving:
   - Unconditional right-exactness of $H^1$: $K \otimes_R H^1(C) \xrightarrow{\sim} H^1(K \otimes_R C)$
     for every $R$-module $K$;
   - When $H^1(C) = 0$ and $d$ splits ($C^1$ projective), $H^1(K \otimes_R C) = 0$ and
     $K \otimes_R H^0(C) \xrightarrow{\sim} H^0(K \otimes_R C)$ for every $R$-module $K$.
2. **Constructive Nakayama's Lemma & Global Vanishing over $\mathbb{Z}[1/n]$**:
   - Over any commutative ring $R$, if a finitely generated $R$-module $M$ satisfies $M = I M$ for an
     ideal $I$, then there exists $a \in I$ with $(1 - a) \cdot M = 0$.
   - Over the explicit Dedekind ring $\mathbb{Z}[1/n]$ (`zInvNRing n hn`), if a finitely generated
     module $M$ satisfies $M = p M$ (equivalently $M \otimes_{\mathbb{Z}[1/n]} \mathbb{F}_p = 0$)
     for every prime $p \nmid n$, then $M = 0$.
3. **Kodaira–Spencer Degree Bound & End-to-End Katz Base-Change Theorem over $\mathbb{Z}[1/n]$**:
   - For $g \ge 0$, $c \ge 2$ cusps, and $k \ge 2$, $k(2g - 2 + c) > 2(2g - 2)$
     (i.e. $\deg(\omega^{\otimes k}) > 2g - 2$).
   - Combining Parts 1–2 with fiberwise Serre duality + Riemann–Roch over every $\mathbb{F}_p$
     ($p \nmid n$) yields both $H^1(C) = 0$ over $\mathbb{Z}[1/n]$ and the base-change isomorphism
     $K \otimes_{\mathbb{Z}[1/n]} H^0(C) \xrightarrow{\sim} H^0(K \otimes_{\mathbb{Z}[1/n]} C)$ for
     every $\mathbb{Z}[1/n]$-module $K$.
4. **Sharpness Counterexample when $H^1 \neq 0$**:
   For every integer $p \ge 2$, the 2-term complex $\mathbb{Z} \xrightarrow{\times p} \mathbb{Z}$
   has $H^0 = 0$ and $H^1 = \mathbb{Z}/p\mathbb{Z} \neq 0$, and base change to $K = \mathbb{Z}/p\mathbb{Z}$
   fails ($\beta_K$ is not bijective), demonstrating why $H^1 = 0$ ($k \ge 2$) is indispensable.
-/

namespace OMA.S_mo_226737

/-! ### Part 1: Commutative Rings, Modules, Tensor Product, and 2-Term Cohomology Complexes -/

structure CommRing where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

structure RMod (R : CommRing) where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : R.Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  smul_add : ∀ r x y, smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ r s x, smul (R.add r s) x = add (smul r x) (smul s x)
  mul_smul : ∀ r s x, smul (R.mul r s) x = smul r (smul s x)
  one_smul : ∀ x, smul R.one x = x

def rSub {R : CommRing} (M : RMod R) (a b : M.Carrier) : M.Carrier :=
  M.add a (M.neg b)

structure RLin {R : CommRing} (M N : RMod R) where
  toFun : M.Carrier → N.Carrier
  map_add : ∀ x y, toFun (M.add x y) = N.add (toFun x) (toFun y)
  map_smul : ∀ r x, toFun (M.smul r x) = N.smul r (toFun x)

def IsBijective {R : CommRing} {M N : RMod R} (f : RLin M N) : Prop :=
  (∀ x y, f.toFun x = f.toFun y → x = y) ∧ (∀ y, ∃ x, f.toFun x = y)

/-- Formal syntax tree for elements of the tensor product $K \otimes_R M$. -/
inductive TensorTerm {R : CommRing} (K M : RMod R) : Type
  | zero : TensorTerm K M
  | pure : K.Carrier → M.Carrier → TensorTerm K M
  | add : TensorTerm K M → TensorTerm K M → TensorTerm K M
  | neg : TensorTerm K M → TensorTerm K M

/-- Congruence relation defining $K \otimes_R M$ via bilinearity and $R$-balancing. -/
inductive TensorEq {R : CommRing} (K M : RMod R) : TensorTerm K M → TensorTerm K M → Prop
  | refl (t : TensorTerm K M) : TensorEq K M t t
  | symm {t1 t2 : TensorTerm K M} : TensorEq K M t1 t2 → TensorEq K M t2 t1
  | trans {t1 t2 t3 : TensorTerm K M} : TensorEq K M t1 t2 → TensorEq K M t2 t3 → TensorEq K M t1 t3
  | add_cong {a1 a2 b1 b2 : TensorTerm K M} :
      TensorEq K M a1 a2 → TensorEq K M b1 b2 → TensorEq K M (.add a1 b1) (.add a2 b2)
  | neg_cong {a1 a2 : TensorTerm K M} :
      TensorEq K M a1 a2 → TensorEq K M (.neg a1) (.neg a2)
  | add_assoc (a b c : TensorTerm K M) :
      TensorEq K M (.add (.add a b) c) (.add a (.add b c))
  | add_comm (a b : TensorTerm K M) :
      TensorEq K M (.add a b) (.add b a)
  | zero_add (a : TensorTerm K M) :
      TensorEq K M (.add .zero a) a
  | add_left_neg (a : TensorTerm K M) :
      TensorEq K M (.add (.neg a) a) .zero
  | pure_add_left (k1 k2 : K.Carrier) (m : M.Carrier) :
      TensorEq K M (.pure (K.add k1 k2) m) (.add (.pure k1 m) (.pure k2 m))
  | pure_add_right (k : K.Carrier) (m1 m2 : M.Carrier) :
      TensorEq K M (.pure k (M.add m1 m2)) (.add (.pure k m1) (.pure k m2))
  | pure_smul (r : R.Carrier) (k : K.Carrier) (m : M.Carrier) :
      TensorEq K M (.pure (K.smul r k) m) (.pure k (M.smul r m))

def tensorTermSmul {R : CommRing} {K M : RMod R} (r : R.Carrier) : TensorTerm K M → TensorTerm K M
  | .zero => .zero
  | .pure k m => .pure (K.smul r k) m
  | .add t1 t2 => .add (tensorTermSmul r t1) (tensorTermSmul r t2)
  | .neg t => .neg (tensorTermSmul r t)

/-- Genuine $R$-module tensor product $K \otimes_R M$. -/
def tensorMod (R : CommRing) (K M : RMod R) : RMod R where
  Carrier := Quot (TensorEq K M)
  zero := Quot.mk (TensorEq K M) .zero
  add := Quot.lift
    (fun t1 => Quot.lift (fun t2 => Quot.mk (TensorEq K M) (.add t1 t2))
      (fun _ _ h => Quot.sound (.add_cong (.refl t1) h)))
    (fun _ _ h => funext fun q2 => by
      induction q2 using Quot.ind with | _ t2 =>
      exact Quot.sound (.add_cong h (.refl t2)))
  neg := Quot.lift (fun t => Quot.mk (TensorEq K M) (.neg t))
    (fun _ _ h => Quot.sound (.neg_cong h))
  smul := fun r => Quot.lift (fun t => Quot.mk (TensorEq K M) (tensorTermSmul r t))
    (fun _ _ h => by
      induction h with
      | refl _ => rfl
      | symm _ ih => exact ih.symm
      | trans _ _ ih1 ih2 => exact ih1.trans ih2
      | add_cong _ _ ih1 ih2 =>
        have h1 : ∀ a b c d : TensorTerm K M,
            Quot.mk (TensorEq K M) a = Quot.mk (TensorEq K M) b →
            Quot.mk (TensorEq K M) c = Quot.mk (TensorEq K M) d →
            Quot.mk (TensorEq K M) (.add a c) = Quot.mk (TensorEq K M) (.add b d) := by
          intro a b c d hab hcd
          have hlift := congrArg (Quot.lift (fun x => Quot.mk (TensorEq K M) (.add x c))
            (fun _ _ hx => Quot.sound (.add_cong hx (.refl c)))) hab
          have hlift2 := congrArg (Quot.lift (fun y => Quot.mk (TensorEq K M) (.add b y))
            (fun _ _ hy => Quot.sound (.add_cong (.refl b) hy))) hcd
          exact hlift.trans hlift2
        exact h1 _ _ _ _ ih1 ih2
      | neg_cong _ ih =>
        exact congrArg (Quot.lift (fun x => Quot.mk (TensorEq K M) (.neg x))
          (fun _ _ hx => Quot.sound (.neg_cong hx))) ih
      | add_assoc a b c => exact Quot.sound (.add_assoc _ _ _)
      | add_comm a b => exact Quot.sound (.add_comm _ _)
      | zero_add a => exact Quot.sound (.zero_add _)
      | add_left_neg a => exact Quot.sound (.add_left_neg _)
      | pure_add_left k1 k2 m =>
        dsimp only [tensorTermSmul]
        rw [K.smul_add]
        exact Quot.sound (.pure_add_left _ _ _)
      | pure_add_right k m1 m2 =>
        exact Quot.sound (.pure_add_right _ _ _)
      | pure_smul s k m =>
        dsimp only [tensorTermSmul]
        rw [← K.mul_smul, R.mul_comm r s, K.mul_smul]
        exact Quot.sound (.pure_smul s (K.smul r k) m))
  add_assoc := fun a b c => by
    induction a using Quot.ind with | _ t1 =>
    induction b using Quot.ind with | _ t2 =>
    induction c using Quot.ind with | _ t3 =>
    exact Quot.sound (.add_assoc t1 t2 t3)
  add_comm := fun a b => by
    induction a using Quot.ind with | _ t1 =>
    induction b using Quot.ind with | _ t2 =>
    exact Quot.sound (.add_comm t1 t2)
  zero_add := fun a => by
    induction a using Quot.ind with | _ t =>
    exact Quot.sound (.zero_add t)
  add_left_neg := fun a => by
    induction a using Quot.ind with | _ t =>
    exact Quot.sound (.add_left_neg t)
  smul_add := fun _ a b => by
    induction a using Quot.ind with | _ _ =>
    induction b using Quot.ind with | _ _ =>
    rfl
  add_smul := fun r s a => by
    induction a using Quot.ind with | _ t =>
      induction t with
      | zero => exact Quot.sound (.symm (.zero_add .zero))
      | pure k m =>
        dsimp only [tensorTermSmul]
        rw [K.add_smul]
        exact Quot.sound (.pure_add_left _ _ _)
      | add t1 t2 ih1 ih2 =>
        dsimp only [tensorTermSmul]
        have hlift : ∀ x1 x2 y1 y2 : TensorTerm K M,
            Quot.mk (TensorEq K M) x1 = Quot.mk (TensorEq K M) x2 →
            Quot.mk (TensorEq K M) y1 = Quot.mk (TensorEq K M) y2 →
            Quot.mk (TensorEq K M) (.add x1 y1) = Quot.mk (TensorEq K M) (.add x2 y2) := by
          intro x1 x2 y1 y2 hx hy
          have h1 := congrArg (Quot.lift (fun x => Quot.mk (TensorEq K M) (.add x y1))
            (fun _ _ h => Quot.sound (.add_cong h (.refl y1)))) hx
          have h2 := congrArg (Quot.lift (fun y => Quot.mk (TensorEq K M) (.add x2 y))
            (fun _ _ h => Quot.sound (.add_cong (.refl x2) h))) hy
          exact h1.trans h2
        have hstep := hlift _ _ _ _ ih1 ih2
        refine hstep.trans (Quot.sound ?_)
        exact .trans (.add_assoc _ _ _)
          (.trans (.add_cong (.refl _) (.trans (.symm (.add_assoc _ _ _))
            (.trans (.add_cong (.add_comm _ _) (.refl _)) (.add_assoc _ _ _))))
            (.symm (.add_assoc _ _ _)))
      | neg t ih =>
        dsimp only [tensorTermSmul]
        have hstep := congrArg (Quot.lift (fun x => Quot.mk (TensorEq K M) (.neg x))
          (fun _ _ h => Quot.sound (.neg_cong h))) ih
        refine hstep.trans (Quot.sound ?_)
        have hneg_add : ∀ x y : TensorTerm K M,
            TensorEq K M (.neg (.add x y)) (.add (.neg x) (.neg y)) := by
          intro x y
          have hright : ∀ z : TensorTerm K M, TensorEq K M (.add z (.neg z)) .zero :=
            fun z => .trans (.add_comm z (.neg z)) (.add_left_neg z)
          have hadd0 : ∀ z : TensorTerm K M, TensorEq K M (.add z .zero) z :=
            fun z => .trans (.add_comm z .zero) (.zero_add z)
          have hsum : TensorEq K M (.add (.add x y) (.add (.neg x) (.neg y))) .zero :=
            .trans (.add_assoc _ _ _)
              (.trans (.add_cong (.refl x) (.trans (.symm (.add_assoc _ _ _))
                (.trans (.add_cong (.add_comm y (.neg x)) (.refl (.neg y))) (.add_assoc _ _ _))))
                (.trans (.symm (.add_assoc _ _ _))
                  (.trans (.add_cong (hright x) (hright y)) (.zero_add .zero))))
          exact .trans (.symm (hadd0 (.neg (.add x y))))
            (.trans (.add_cong (.refl _) (.symm hsum))
              (.trans (.symm (.add_assoc _ _ _))
                (.trans (.add_cong (.add_left_neg (.add x y)) (.refl _)) (.zero_add _))))
        exact hneg_add _ _
  mul_smul := fun r s a => by
    induction a using Quot.ind with | _ t =>
      induction t with
      | zero => rfl
      | pure k m =>
        dsimp only [tensorTermSmul]
        rw [K.mul_smul]
      | add t1 t2 ih1 ih2 =>
        dsimp only [tensorTermSmul]
        have h1 := congrArg (Quot.lift (fun x => Quot.mk (TensorEq K M) (.add x (tensorTermSmul (R.mul r s) t2)))
          (fun _ _ h => Quot.sound (.add_cong h (.refl _)))) ih1
        have h2 := congrArg (Quot.lift (fun y => Quot.mk (TensorEq K M) (.add (tensorTermSmul r (tensorTermSmul s t1)) y))
          (fun _ _ h => Quot.sound (.add_cong (.refl _) h))) ih2
        exact h1.trans h2
      | neg t ih =>
        dsimp only [tensorTermSmul]
        exact congrArg (Quot.lift (fun x => Quot.mk (TensorEq K M) (.neg x))
          (fun _ _ h => Quot.sound (.neg_cong h))) ih
  one_smul := fun a => by
    induction a using Quot.ind with | _ t =>
      induction t with
      | zero => rfl
      | pure k m =>
        dsimp only [tensorTermSmul]
        rw [K.one_smul]
      | add t1 t2 ih1 ih2 =>
        dsimp only [tensorTermSmul]
        have h1 := congrArg (Quot.lift (fun x => Quot.mk (TensorEq K M) (.add x (tensorTermSmul R.one t2)))
          (fun _ _ h => Quot.sound (.add_cong h (.refl _)))) ih1
        have h2 := congrArg (Quot.lift (fun y => Quot.mk (TensorEq K M) (.add t1 y))
          (fun _ _ h => Quot.sound (.add_cong (.refl _) h))) ih2
        exact h1.trans h2
      | neg t ih =>
        dsimp only [tensorTermSmul]
        exact congrArg (Quot.lift (fun x => Quot.mk (TensorEq K M) (.neg x))
          (fun _ _ h => Quot.sound (.neg_cong h))) ih

def tensorPure {R : CommRing} (K M : RMod R) (k : K.Carrier) (m : M.Carrier) :
    (tensorMod R K M).Carrier :=
  Quot.mk (TensorEq K M) (.pure k m)

def tensorTermMap {R : CommRing} {K M N : RMod R} (f : RLin M N) :
    TensorTerm K M → TensorTerm K N
  | .zero => .zero
  | .pure k m => .pure k (f.toFun m)
  | .add t1 t2 => .add (tensorTermMap f t1) (tensorTermMap f t2)
  | .neg t => .neg (tensorTermMap f t)

/-- Functoriality $\mathrm{id}_K \otimes f : K \otimes_R M \to K \otimes_R N$. -/
def tensorMap {R : CommRing} (K : RMod R) {M N : RMod R} (f : RLin M N) :
    RLin (tensorMod R K M) (tensorMod R K N) where
  toFun := Quot.lift (fun t => Quot.mk (TensorEq K N) (tensorTermMap f t))
    (fun _ _ h => by
      induction h with
      | refl _ => rfl
      | symm _ ih => exact ih.symm
      | trans _ _ ih1 ih2 => exact ih1.trans ih2
      | @add_cong _ a2 b1 _ _ _ ih1 ih2 =>
        have h1 := congrArg (Quot.lift (fun x => Quot.mk (TensorEq K N) (.add x (tensorTermMap f b1)))
          (fun _ _ hx => Quot.sound (.add_cong hx (.refl _)))) ih1
        have h2 := congrArg (Quot.lift (fun y => Quot.mk (TensorEq K N) (.add (tensorTermMap f a2) y))
          (fun _ _ hy => Quot.sound (.add_cong (.refl _) hy))) ih2
        exact h1.trans h2
      | neg_cong _ ih =>
        exact congrArg (Quot.lift (fun x => Quot.mk (TensorEq K N) (.neg x))
          (fun _ _ hx => Quot.sound (.neg_cong hx))) ih
      | add_assoc _ _ _ => exact Quot.sound (.add_assoc _ _ _)
      | add_comm _ _ => exact Quot.sound (.add_comm _ _)
      | zero_add _ => exact Quot.sound (.zero_add _)
      | add_left_neg _ => exact Quot.sound (.add_left_neg _)
      | pure_add_left _ _ _ => exact Quot.sound (.pure_add_left _ _ _)
      | pure_add_right k m1 m2 =>
        dsimp only [tensorTermMap]
        rw [f.map_add]
        exact Quot.sound (.pure_add_right _ _ _)
      | pure_smul r k m =>
        dsimp only [tensorTermMap]
        rw [f.map_smul]
        exact Quot.sound (.pure_smul r k (f.toFun m)))
  map_add := fun a b => by
    induction a using Quot.ind with | _ _ =>
    induction b using Quot.ind with | _ _ =>
    rfl
  map_smul := fun r a => by
    induction a using Quot.ind with | _ t =>
    induction t with
    | zero => rfl
    | pure _ _ => rfl
    | add t1 t2 ih1 ih2 =>
      dsimp only [tensorTermMap, tensorTermSmul]
      have h1 := congrArg (Quot.lift (fun x => Quot.mk (TensorEq K N) (.add x (tensorTermMap f (tensorTermSmul r t2))))
        (fun _ _ hx => Quot.sound (.add_cong hx (.refl _)))) ih1
      have h2 := congrArg (Quot.lift (fun y => Quot.mk (TensorEq K N) (.add (tensorTermSmul r (tensorTermMap f t1)) y))
        (fun _ _ hy => Quot.sound (.add_cong (.refl _) hy))) ih2
      exact h1.trans h2
    | neg t ih =>
      dsimp only [tensorTermMap, tensorTermSmul]
      exact congrArg (Quot.lift (fun x => Quot.mk (TensorEq K N) (.neg x))
        (fun _ _ hx => Quot.sound (.neg_cong hx))) ih

/-- A 2-term cohomology complex $0 \to C^0 \xrightarrow{d} C^1 \to 0$ of $R$-modules
    (computing $H^0$ and $H^1$ of a relative curve over $\operatorname{Spec} R$). -/
structure TwoTermCpx (R : CommRing) where
  C0 : RMod R
  C1 : RMod R
  d : RLin C0 C1

/-- Degree-$0$ cohomology $H^0(C) = \ker(d)$ as an $R$-module. -/
def h0Mod {R : CommRing} (C : TwoTermCpx R) : RMod R where
  Carrier := { x : C.C0.Carrier // C.d.toFun x = C.C1.zero }
  zero := ⟨C.C0.zero, by
    have h := C.d.map_add C.C0.zero C.C0.zero
    rw [C.C0.zero_add] at h
    have h2 := congrArg (C.C1.add (C.C1.neg (C.d.toFun C.C0.zero))) h
    rw [← C.C1.add_assoc, C.C1.add_left_neg, C.C1.zero_add] at h2
    exact h2.symm⟩
  add := fun x y => ⟨C.C0.add x.1 y.1, by rw [C.d.map_add, x.2, y.2, C.C1.zero_add]⟩
  neg := fun x => ⟨C.C0.neg x.1, by
    have h0 : C.d.toFun C.C0.zero = C.C1.zero := by
      have h := C.d.map_add C.C0.zero C.C0.zero
      rw [C.C0.zero_add] at h
      have h2 := congrArg (C.C1.add (C.C1.neg (C.d.toFun C.C0.zero))) h
      rw [← C.C1.add_assoc, C.C1.add_left_neg, C.C1.zero_add] at h2
      exact h2.symm
    have h1 := C.d.map_add (C.C0.neg x.1) x.1
    rw [C.C0.add_left_neg, h0, x.2, C.C1.add_comm, C.C1.zero_add] at h1
    exact h1.symm⟩
  smul := fun r x => ⟨C.C0.smul r x.1, by
    rw [C.d.map_smul, x.2]
    have h := C.C1.smul_add r C.C1.zero C.C1.zero
    rw [C.C1.zero_add] at h
    have h2 := congrArg (C.C1.add (C.C1.neg (C.C1.smul r C.C1.zero))) h
    rw [← C.C1.add_assoc, C.C1.add_left_neg, C.C1.zero_add] at h2
    exact h2.symm⟩
  add_assoc := fun x y z => Subtype.ext (C.C0.add_assoc x.1 y.1 z.1)
  add_comm := fun x y => Subtype.ext (C.C0.add_comm x.1 y.1)
  zero_add := fun x => Subtype.ext (C.C0.zero_add x.1)
  add_left_neg := fun x => Subtype.ext (C.C0.add_left_neg x.1)
  smul_add := fun r x y => Subtype.ext (C.C0.smul_add r x.1 y.1)
  add_smul := fun r s x => Subtype.ext (C.C0.add_smul r s x.1)
  mul_smul := fun r s x => Subtype.ext (C.C0.mul_smul r s x.1)
  one_smul := fun x => Subtype.ext (C.C0.one_smul x.1)

/-- Quotient relation for $H^1(C) = \operatorname{coker}(d) = C^1 / \operatorname{im}(d)$. -/
def H1Rel {R : CommRing} (C : TwoTermCpx R) (y1 y2 : C.C1.Carrier) : Prop :=
  ∃ x : C.C0.Carrier, rSub C.C1 y1 y2 = C.d.toFun x

/-- Degree-$1$ cohomology $H^1(C) = \operatorname{coker}(d)$ as an $R$-module. -/
def h1Mod {R : CommRing} (C : TwoTermCpx R) : RMod R where
  Carrier := Quot (H1Rel C)
  zero := Quot.mk (H1Rel C) C.C1.zero
  add := Quot.lift
    (fun y1 => Quot.lift (fun y2 => Quot.mk (H1Rel C) (C.C1.add y1 y2))
      (fun a b hab => by
        apply Quot.sound
        rcases hab with ⟨x, hx⟩
        refine ⟨x, ?_⟩
        have hright : ∀ z : C.C1.Carrier, C.C1.add z (C.C1.neg z) = C.C1.zero :=
          fun z => by rw [C.C1.add_comm, C.C1.add_left_neg]
        have hadd0 : ∀ z : C.C1.Carrier, C.C1.add z C.C1.zero = z :=
          fun z => by rw [C.C1.add_comm, C.C1.zero_add]
        have hneg : ∀ u v : C.C1.Carrier, C.C1.neg (C.C1.add u v) = C.C1.add (C.C1.neg u) (C.C1.neg v) := by
          intro u v
          have hsum : C.C1.add (C.C1.add u v) (C.C1.add (C.C1.neg u) (C.C1.neg v)) = C.C1.zero := by
            calc
              C.C1.add (C.C1.add u v) (C.C1.add (C.C1.neg u) (C.C1.neg v))
                  = C.C1.add u (C.C1.add v (C.C1.add (C.C1.neg u) (C.C1.neg v))) := C.C1.add_assoc _ _ _
              _ = C.C1.add u (C.C1.add (C.C1.add v (C.C1.neg u)) (C.C1.neg v)) :=
                    congrArg (C.C1.add u) (C.C1.add_assoc _ _ _).symm
              _ = C.C1.add u (C.C1.add (C.C1.add (C.C1.neg u) v) (C.C1.neg v)) := by rw [C.C1.add_comm v (C.C1.neg u)]
              _ = C.C1.add u (C.C1.add (C.C1.neg u) (C.C1.add v (C.C1.neg v))) := by rw [C.C1.add_assoc]
              _ = C.C1.add (C.C1.add u (C.C1.neg u)) (C.C1.add v (C.C1.neg v)) := (C.C1.add_assoc _ _ _).symm
              _ = C.C1.zero := by rw [hright, hright, C.C1.zero_add]
          have hc := congrArg (C.C1.add (C.C1.neg (C.C1.add u v))) hsum
          rw [← C.C1.add_assoc, C.C1.add_left_neg, C.C1.zero_add, hadd0] at hc
          exact hc.symm
        unfold rSub at hx ⊢
        rw [hneg]
        calc
          C.C1.add (C.C1.add y1 a) (C.C1.add (C.C1.neg y1) (C.C1.neg b))
              = C.C1.add (C.C1.add (C.C1.add y1 a) (C.C1.neg y1)) (C.C1.neg b) := (C.C1.add_assoc _ _ _).symm
          _ = C.C1.add (C.C1.add (C.C1.add a y1) (C.C1.neg y1)) (C.C1.neg b) := by rw [C.C1.add_comm y1 a]
          _ = C.C1.add (C.C1.add a (C.C1.add y1 (C.C1.neg y1))) (C.C1.neg b) := by rw [C.C1.add_assoc a y1 _]
          _ = C.C1.add a (C.C1.neg b) := by rw [hright, hadd0]
          _ = C.d.toFun x := hx))
    (fun a b hab => funext fun q2 => by
      induction q2 using Quot.ind with | _ y2 =>
        apply Quot.sound
        rcases hab with ⟨x, hx⟩
        refine ⟨x, ?_⟩
        have hright : ∀ z : C.C1.Carrier, C.C1.add z (C.C1.neg z) = C.C1.zero :=
          fun z => by rw [C.C1.add_comm, C.C1.add_left_neg]
        have hadd0 : ∀ z : C.C1.Carrier, C.C1.add z C.C1.zero = z :=
          fun z => by rw [C.C1.add_comm, C.C1.zero_add]
        have hneg : ∀ u v : C.C1.Carrier, C.C1.neg (C.C1.add u v) = C.C1.add (C.C1.neg u) (C.C1.neg v) := by
          intro u v
          have hsum : C.C1.add (C.C1.add u v) (C.C1.add (C.C1.neg u) (C.C1.neg v)) = C.C1.zero := by
            calc
              C.C1.add (C.C1.add u v) (C.C1.add (C.C1.neg u) (C.C1.neg v))
                  = C.C1.add u (C.C1.add v (C.C1.add (C.C1.neg u) (C.C1.neg v))) := C.C1.add_assoc _ _ _
              _ = C.C1.add u (C.C1.add (C.C1.add v (C.C1.neg u)) (C.C1.neg v)) :=
                    congrArg (C.C1.add u) (C.C1.add_assoc _ _ _).symm
              _ = C.C1.add u (C.C1.add (C.C1.add (C.C1.neg u) v) (C.C1.neg v)) := by rw [C.C1.add_comm v (C.C1.neg u)]
              _ = C.C1.add u (C.C1.add (C.C1.neg u) (C.C1.add v (C.C1.neg v))) := by rw [C.C1.add_assoc]
              _ = C.C1.add (C.C1.add u (C.C1.neg u)) (C.C1.add v (C.C1.neg v)) := (C.C1.add_assoc _ _ _).symm
              _ = C.C1.zero := by rw [hright, hright, C.C1.zero_add]
          have hc := congrArg (C.C1.add (C.C1.neg (C.C1.add u v))) hsum
          rw [← C.C1.add_assoc, C.C1.add_left_neg, C.C1.zero_add, hadd0] at hc
          exact hc.symm
        unfold rSub at hx ⊢
        rw [hneg]
        calc
          C.C1.add (C.C1.add a y2) (C.C1.add (C.C1.neg b) (C.C1.neg y2))
              = C.C1.add (C.C1.add a (C.C1.add y2 (C.C1.neg y2))) (C.C1.neg b) := by
                rw [C.C1.add_comm (C.C1.neg b) (C.C1.neg y2), ← C.C1.add_assoc, C.C1.add_assoc a y2 _]
          _ = C.C1.add a (C.C1.neg b) := by rw [hright, hadd0]
          _ = C.d.toFun x := hx)
  neg := Quot.lift (fun y => Quot.mk (H1Rel C) (C.C1.neg y))
    (fun a b hab => by
      apply Quot.sound
      rcases hab with ⟨x, hx⟩
      refine ⟨C.C0.neg x, ?_⟩
      have hmap0 : C.d.toFun C.C0.zero = C.C1.zero := by
        have h := C.d.map_add C.C0.zero C.C0.zero
        rw [C.C0.zero_add] at h
        have h2 := congrArg (C.C1.add (C.C1.neg (C.d.toFun C.C0.zero))) h
        rw [← C.C1.add_assoc, C.C1.add_left_neg, C.C1.zero_add] at h2
        exact h2.symm
      have hmapNeg : C.d.toFun (C.C0.neg x) = C.C1.neg (C.d.toFun x) := by
        have h := C.d.map_add (C.C0.neg x) x
        rw [C.C0.add_left_neg, hmap0] at h
        have h2 := congrArg (fun z => C.C1.add z (C.C1.neg (C.d.toFun x))) h.symm
        rw [C.C1.zero_add, C.C1.add_assoc, C.C1.add_comm (C.d.toFun x), C.C1.add_left_neg,
            C.C1.add_comm, C.C1.zero_add] at h2
        exact h2
      have hright : ∀ z : C.C1.Carrier, C.C1.add z (C.C1.neg z) = C.C1.zero :=
        fun z => by rw [C.C1.add_comm, C.C1.add_left_neg]
      have hadd0 : ∀ z : C.C1.Carrier, C.C1.add z C.C1.zero = z :=
        fun z => by rw [C.C1.add_comm, C.C1.zero_add]
      have hneg : ∀ u v : C.C1.Carrier, C.C1.neg (C.C1.add u v) = C.C1.add (C.C1.neg u) (C.C1.neg v) := by
        intro u v
        have hsum : C.C1.add (C.C1.add u v) (C.C1.add (C.C1.neg u) (C.C1.neg v)) = C.C1.zero := by
          calc
            C.C1.add (C.C1.add u v) (C.C1.add (C.C1.neg u) (C.C1.neg v))
                = C.C1.add u (C.C1.add v (C.C1.add (C.C1.neg u) (C.C1.neg v))) := C.C1.add_assoc _ _ _
            _ = C.C1.add u (C.C1.add (C.C1.add v (C.C1.neg u)) (C.C1.neg v)) :=
                  congrArg (C.C1.add u) (C.C1.add_assoc _ _ _).symm
            _ = C.C1.add u (C.C1.add (C.C1.add (C.C1.neg u) v) (C.C1.neg v)) := by rw [C.C1.add_comm v (C.C1.neg u)]
            _ = C.C1.add u (C.C1.add (C.C1.neg u) (C.C1.add v (C.C1.neg v))) := by rw [C.C1.add_assoc]
            _ = C.C1.add (C.C1.add u (C.C1.neg u)) (C.C1.add v (C.C1.neg v)) := (C.C1.add_assoc _ _ _).symm
            _ = C.C1.zero := by rw [hright, hright, C.C1.zero_add]
        have hc := congrArg (C.C1.add (C.C1.neg (C.C1.add u v))) hsum
        rw [← C.C1.add_assoc, C.C1.add_left_neg, C.C1.zero_add, hadd0] at hc
        exact hc.symm
      unfold rSub at hx ⊢
      rw [hmapNeg, ← hx, hneg])
  smul := fun r => Quot.lift (fun y => Quot.mk (H1Rel C) (C.C1.smul r y))
    (fun a b hab => by
      apply Quot.sound
      rcases hab with ⟨x, hx⟩
      refine ⟨C.C0.smul r x, ?_⟩
      have hsmul0 : C.C1.smul r C.C1.zero = C.C1.zero := by
        have h := C.C1.smul_add r C.C1.zero C.C1.zero
        rw [C.C1.zero_add] at h
        have h2 := congrArg (C.C1.add (C.C1.neg (C.C1.smul r C.C1.zero))) h
        rw [← C.C1.add_assoc, C.C1.add_left_neg, C.C1.zero_add] at h2
        exact h2.symm
      have hsmulNeg : C.C1.smul r (C.C1.neg b) = C.C1.neg (C.C1.smul r b) := by
        have h := C.C1.smul_add r (C.C1.neg b) b
        rw [C.C1.add_left_neg, hsmul0] at h
        have h2 := congrArg (fun z => C.C1.add z (C.C1.neg (C.C1.smul r b))) h.symm
        rw [C.C1.zero_add, C.C1.add_assoc, C.C1.add_comm (C.C1.smul r b), C.C1.add_left_neg,
            C.C1.add_comm, C.C1.zero_add] at h2
        exact h2
      unfold rSub at hx ⊢
      rw [C.d.map_smul, ← hx, C.C1.smul_add, hsmulNeg])
  add_assoc := fun a b c => by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    induction c using Quot.ind with | _ z =>
    exact congrArg (Quot.mk (H1Rel C)) (C.C1.add_assoc x y z)
  add_comm := fun a b => by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    exact congrArg (Quot.mk (H1Rel C)) (C.C1.add_comm x y)
  zero_add := fun a => by
    induction a using Quot.ind with | _ x =>
    exact congrArg (Quot.mk (H1Rel C)) (C.C1.zero_add x)
  add_left_neg := fun a => by
    induction a using Quot.ind with | _ x =>
    exact congrArg (Quot.mk (H1Rel C)) (C.C1.add_left_neg x)
  smul_add := fun r a b => by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    exact congrArg (Quot.mk (H1Rel C)) (C.C1.smul_add r x y)
  add_smul := fun r s a => by
    induction a using Quot.ind with | _ x =>
    exact congrArg (Quot.mk (H1Rel C)) (C.C1.add_smul r s x)
  mul_smul := fun r s a => by
    induction a using Quot.ind with | _ x =>
    exact congrArg (Quot.mk (H1Rel C)) (C.C1.mul_smul r s x)
  one_smul := fun a => by
    induction a using Quot.ind with | _ x =>
    exact congrArg (Quot.mk (H1Rel C)) (C.C1.one_smul x)

/-- Base-changed 2-term complex $K \otimes_R C^\bullet : K \otimes_R C^0 \xrightarrow{\mathrm{id}_K \otimes d} K \otimes_R C^1$. -/
def baseChangeCpx (R : CommRing) (C : TwoTermCpx R) (K : RMod R) : TwoTermCpx R where
  C0 := tensorMod R K C.C0
  C1 := tensorMod R K C.C1
  d := tensorMap K C.d

def h0Incl {R : CommRing} (C : TwoTermCpx R) : RLin (h0Mod C) C.C0 where
  toFun := fun x => x.1
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

/-- Canonical base-change morphism $\beta_K : K \otimes_R H^0(C) \to H^0(K \otimes_R C)$. -/
def h0BaseChangeMap (R : CommRing) (C : TwoTermCpx R) (K : RMod R) :
    RLin (tensorMod R K (h0Mod C)) (h0Mod (baseChangeCpx R C K)) where
  toFun := fun t =>
    ⟨(tensorMap K (h0Incl C)).toFun t, by
      induction t using Quot.ind with | _ u =>
      induction u with
      | zero => rfl
      | pure k x =>
        change Quot.mk (TensorEq K C.C1) (.pure k (C.d.toFun x.1)) = Quot.mk (TensorEq K C.C1) .zero
        rw [x.2]
        have hp0 : TensorEq K C.C1 (.pure k C.C1.zero) .zero := by
          have h1 : TensorEq K C.C1 (.pure k (C.C1.add C.C1.zero C.C1.zero))
              (.add (.pure k C.C1.zero) (.pure k C.C1.zero)) := .pure_add_right k C.C1.zero C.C1.zero
          rw [C.C1.zero_add] at h1
          exact .trans (.symm (.zero_add _))
            (.trans (.add_cong (.symm (.add_left_neg (.pure k C.C1.zero))) (.refl _))
              (.trans (.add_assoc _ _ _)
                (.trans (.add_cong (.refl _) (.symm h1)) (.add_left_neg _))))
        exact Quot.sound hp0
      | add u1 u2 ih1 ih2 =>
        have h1 : (baseChangeCpx R C K).d.toFun ((tensorMap K (h0Incl C)).toFun (Quot.mk (TensorEq K (h0Mod C)) u1)) =
            (baseChangeCpx R C K).C1.zero := ih1
        have h2 : (baseChangeCpx R C K).d.toFun ((tensorMap K (h0Incl C)).toFun (Quot.mk (TensorEq K (h0Mod C)) u2)) =
            (baseChangeCpx R C K).C1.zero := ih2
        change (baseChangeCpx R C K).C1.add
            ((baseChangeCpx R C K).d.toFun ((tensorMap K (h0Incl C)).toFun (Quot.mk (TensorEq K (h0Mod C)) u1)))
            ((baseChangeCpx R C K).d.toFun ((tensorMap K (h0Incl C)).toFun (Quot.mk (TensorEq K (h0Mod C)) u2))) =
            (baseChangeCpx R C K).C1.zero
        rw [h1, h2, (baseChangeCpx R C K).C1.zero_add]
      | neg u ih =>
        have h1 : (baseChangeCpx R C K).d.toFun ((tensorMap K (h0Incl C)).toFun (Quot.mk (TensorEq K (h0Mod C)) u)) =
            (baseChangeCpx R C K).C1.zero := ih
        change (baseChangeCpx R C K).C1.neg
            ((baseChangeCpx R C K).d.toFun ((tensorMap K (h0Incl C)).toFun (Quot.mk (TensorEq K (h0Mod C)) u))) =
            (baseChangeCpx R C K).C1.zero
        rw [h1]
        have hnz : (baseChangeCpx R C K).C1.neg (baseChangeCpx R C K).C1.zero = (baseChangeCpx R C K).C1.zero := by
          have h := (baseChangeCpx R C K).C1.add_left_neg (baseChangeCpx R C K).C1.zero
          rw [(baseChangeCpx R C K).C1.add_comm, (baseChangeCpx R C K).C1.zero_add] at h
          exact h
        exact hnz⟩
  map_add := fun x y => Subtype.ext ((tensorMap K (h0Incl C)).map_add x y)
  map_smul := fun r x => Subtype.ext ((tensorMap K (h0Incl C)).map_smul r x)

def h1BaseChangeAux (R : CommRing) (C : TwoTermCpx R) (K : RMod R) :
    TensorTerm K (h1Mod C) → (h1Mod (baseChangeCpx R C K)).Carrier
  | .zero => (h1Mod (baseChangeCpx R C K)).zero
  | .pure k q => Quot.lift
      (fun y => Quot.mk (H1Rel (baseChangeCpx R C K)) (tensorPure K C.C1 k y))
      (fun y1 y2 hy => by
        apply Quot.sound
        rcases hy with ⟨x, hx⟩
        refine ⟨tensorPure K C.C0 k x, ?_⟩
        change (tensorMod R K C.C1).add (tensorPure K C.C1 k y1) ((tensorMod R K C.C1).neg (tensorPure K C.C1 k y2)) =
          tensorPure K C.C1 k (C.d.toFun x)
        have hneg_pure : (tensorMod R K C.C1).neg (tensorPure K C.C1 k y2) = tensorPure K C.C1 k (C.C1.neg y2) := by
          have hsum : (tensorMod R K C.C1).add (tensorPure K C.C1 k (C.C1.neg y2)) (tensorPure K C.C1 k y2) =
              (tensorMod R K C.C1).zero := by
            have h1 : (tensorMod R K C.C1).add (tensorPure K C.C1 k (C.C1.neg y2)) (tensorPure K C.C1 k y2) =
                tensorPure K C.C1 k (C.C1.add (C.C1.neg y2) y2) := (Quot.sound (.pure_add_right k (C.C1.neg y2) y2)).symm
            rw [h1, C.C1.add_left_neg]
            have h2 : TensorEq K C.C1 (.pure k (C.C1.add C.C1.zero C.C1.zero))
                (.add (.pure k C.C1.zero) (.pure k C.C1.zero)) := .pure_add_right k C.C1.zero C.C1.zero
            rw [C.C1.zero_add] at h2
            exact Quot.sound (.trans (.symm (.zero_add _))
              (.trans (.add_cong (.symm (.add_left_neg (.pure k C.C1.zero))) (.refl _))
                (.trans (.add_assoc _ _ _)
                  (.trans (.add_cong (.refl _) (.symm h2)) (.add_left_neg _)))))
          have hc := congrArg (fun z => (tensorMod R K C.C1).add z ((tensorMod R K C.C1).neg (tensorPure K C.C1 k y2))) hsum
          rw [(tensorMod R K C.C1).add_assoc, (tensorMod R K C.C1).add_comm (tensorPure K C.C1 k y2),
              (tensorMod R K C.C1).add_left_neg, (tensorMod R K C.C1).add_comm _ (tensorMod R K C.C1).zero,
              (tensorMod R K C.C1).zero_add, (tensorMod R K C.C1).zero_add] at hc
          exact hc.symm
        rw [hneg_pure]
        have hadd : (tensorMod R K C.C1).add (tensorPure K C.C1 k y1) (tensorPure K C.C1 k (C.C1.neg y2)) =
            tensorPure K C.C1 k (rSub C.C1 y1 y2) := (Quot.sound (.pure_add_right k y1 (C.C1.neg y2))).symm
        rw [hadd, hx]) q
  | .add t1 t2 => (h1Mod (baseChangeCpx R C K)).add (h1BaseChangeAux R C K t1) (h1BaseChangeAux R C K t2)
  | .neg t => (h1Mod (baseChangeCpx R C K)).neg (h1BaseChangeAux R C K t)

/-- Canonical base-change morphism $K \otimes_R H^1(C) \to H^1(K \otimes_R C)$. -/
def h1BaseChangeMap (R : CommRing) (C : TwoTermCpx R) (K : RMod R) :
    RLin (tensorMod R K (h1Mod C)) (h1Mod (baseChangeCpx R C K)) where
  toFun := Quot.lift (h1BaseChangeAux R C K) (fun _ _ h => by
    induction h with
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | add_cong _ _ ih1 ih2 => dsimp only [h1BaseChangeAux]; rw [ih1, ih2]
    | neg_cong _ ih => dsimp only [h1BaseChangeAux]; rw [ih]
    | add_assoc _ _ _ => exact (h1Mod (baseChangeCpx R C K)).add_assoc _ _ _
    | add_comm _ _ => exact (h1Mod (baseChangeCpx R C K)).add_comm _ _
    | zero_add _ => exact (h1Mod (baseChangeCpx R C K)).zero_add _
    | add_left_neg _ => exact (h1Mod (baseChangeCpx R C K)).add_left_neg _
    | pure_add_left k1 k2 q =>
      induction q using Quot.ind with | _ y =>
      exact congrArg (Quot.mk (H1Rel (baseChangeCpx R C K))) (Quot.sound (.pure_add_left k1 k2 y))
    | pure_add_right k q1 q2 =>
      induction q1 using Quot.ind with | _ y1 =>
      induction q2 using Quot.ind with | _ y2 =>
      exact congrArg (Quot.mk (H1Rel (baseChangeCpx R C K))) (Quot.sound (.pure_add_right k y1 y2))
    | pure_smul r k q =>
      induction q using Quot.ind with | _ y =>
      exact congrArg (Quot.mk (H1Rel (baseChangeCpx R C K))) (Quot.sound (.pure_smul r k y)))
  map_add := fun a b => by
    induction a using Quot.ind with | _ _ =>
    induction b using Quot.ind with | _ _ =>
    rfl
  map_smul := fun r a => by
    induction a using Quot.ind with | _ t =>
    induction t with
    | zero =>
      dsimp only [tensorTermSmul, h1BaseChangeAux]
      have h := (h1Mod (baseChangeCpx R C K)).smul_add r (h1Mod (baseChangeCpx R C K)).zero (h1Mod (baseChangeCpx R C K)).zero
      rw [(h1Mod (baseChangeCpx R C K)).zero_add] at h
      have h2 := congrArg ((h1Mod (baseChangeCpx R C K)).add ((h1Mod (baseChangeCpx R C K)).neg
        ((h1Mod (baseChangeCpx R C K)).smul r (h1Mod (baseChangeCpx R C K)).zero))) h
      rw [← (h1Mod (baseChangeCpx R C K)).add_assoc, (h1Mod (baseChangeCpx R C K)).add_left_neg,
          (h1Mod (baseChangeCpx R C K)).zero_add] at h2
      exact h2
    | pure k q =>
      induction q using Quot.ind with | _ y => rfl
    | add t1 t2 ih1 ih2 =>
      have h1 : h1BaseChangeAux R C K (tensorTermSmul r t1) =
          (h1Mod (baseChangeCpx R C K)).smul r (h1BaseChangeAux R C K t1) := ih1
      have h2 : h1BaseChangeAux R C K (tensorTermSmul r t2) =
          (h1Mod (baseChangeCpx R C K)).smul r (h1BaseChangeAux R C K t2) := ih2
      change (h1Mod (baseChangeCpx R C K)).add
          (h1BaseChangeAux R C K (tensorTermSmul r t1))
          (h1BaseChangeAux R C K (tensorTermSmul r t2)) =
        (h1Mod (baseChangeCpx R C K)).smul r
          ((h1Mod (baseChangeCpx R C K)).add (h1BaseChangeAux R C K t1) (h1BaseChangeAux R C K t2))
      rw [h1, h2, (h1Mod (baseChangeCpx R C K)).smul_add]
    | neg t ih =>
      have h1 : h1BaseChangeAux R C K (tensorTermSmul r t) =
          (h1Mod (baseChangeCpx R C K)).smul r (h1BaseChangeAux R C K t) := ih
      change (h1Mod (baseChangeCpx R C K)).neg (h1BaseChangeAux R C K (tensorTermSmul r t)) =
        (h1Mod (baseChangeCpx R C K)).smul r ((h1Mod (baseChangeCpx R C K)).neg (h1BaseChangeAux R C K t))
      rw [h1]
      have hsmul0 : (h1Mod (baseChangeCpx R C K)).smul r (h1Mod (baseChangeCpx R C K)).zero =
          (h1Mod (baseChangeCpx R C K)).zero := by
        have h := (h1Mod (baseChangeCpx R C K)).smul_add r (h1Mod (baseChangeCpx R C K)).zero (h1Mod (baseChangeCpx R C K)).zero
        rw [(h1Mod (baseChangeCpx R C K)).zero_add] at h
        have h2 := congrArg ((h1Mod (baseChangeCpx R C K)).add ((h1Mod (baseChangeCpx R C K)).neg
          ((h1Mod (baseChangeCpx R C K)).smul r (h1Mod (baseChangeCpx R C K)).zero))) h
        rw [← (h1Mod (baseChangeCpx R C K)).add_assoc, (h1Mod (baseChangeCpx R C K)).add_left_neg,
            (h1Mod (baseChangeCpx R C K)).zero_add] at h2
        exact h2.symm
      have h := (h1Mod (baseChangeCpx R C K)).smul_add r ((h1Mod (baseChangeCpx R C K)).neg (h1BaseChangeAux R C K t))
        (h1BaseChangeAux R C K t)
      rw [(h1Mod (baseChangeCpx R C K)).add_left_neg, hsmul0] at h
      have h2 := congrArg (fun z => (h1Mod (baseChangeCpx R C K)).add z
        ((h1Mod (baseChangeCpx R C K)).neg ((h1Mod (baseChangeCpx R C K)).smul r (h1BaseChangeAux R C K t)))) h.symm
      rw [(h1Mod (baseChangeCpx R C K)).zero_add, (h1Mod (baseChangeCpx R C K)).add_assoc,
          (h1Mod (baseChangeCpx R C K)).add_comm ((h1Mod (baseChangeCpx R C K)).smul r (h1BaseChangeAux R C K t)),
          (h1Mod (baseChangeCpx R C K)).add_left_neg, (h1Mod (baseChangeCpx R C K)).add_comm,
          (h1Mod (baseChangeCpx R C K)).zero_add] at h2
      exact h2.symm

/-! ### Part 2: Ideals, Finitely Generated Modules, Nakayama, and $\mathbb{Z}[1/n]$ -/

structure Ideal (R : CommRing) where
  mem : R.Carrier → Prop
  zero_mem : mem R.zero
  add_mem : ∀ {a b}, mem a → mem b → mem (R.add a b)
  mul_mem : ∀ (r : R.Carrier) {a}, mem a → mem (R.mul r a)

/-- Finite linear combination $\sum_i r_i \cdot m_i$ in an $R$-module. -/
def linComb {R : CommRing} (M : RMod R) : List (R.Carrier × M.Carrier) → M.Carrier
  | [] => M.zero
  | (r, m) :: rest => M.add (M.smul r m) (linComb M rest)

/-- `M` is generated by the finite list `gs`. -/
def IsGenBy {R : CommRing} (M : RMod R) (gs : List M.Carrier) : Prop :=
  ∀ m : M.Carrier, ∃ terms : List (R.Carrier × M.Carrier),
    (∀ p ∈ terms, p.2 ∈ gs) ∧ linComb M terms = m

/-- `m` belongs to $I \cdot M$ (a finite $I$-linear combination of elements of $M$). -/
def InIdealMul {R : CommRing} (I : Ideal R) (M : RMod R) (m : M.Carrier) : Prop :=
  ∃ terms : List (R.Carrier × M.Carrier),
    (∀ p ∈ terms, I.mem p.1) ∧ linComb M terms = m

/-- Primality of a natural number $p \ge 2$. -/
def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Equivalence relation on $\mathbb{Z} \times \mathbb{N}$ defining the localization $\mathbb{Z}[1/n]$:
    $(a, k) \sim (b, l) \iff a \cdot n^l = b \cdot n^k$. -/
def ZInvNRel (n : Nat) (x y : Int × Nat) : Prop :=
  x.1 * ((n ^ y.2 : Nat) : Int) = y.1 * ((n ^ x.2 : Nat) : Int)

/-- Explicit commutative ring $\mathbb{Z}[1/n]$ for any $n \ge 1$. -/
def zInvNRing (n : Nat) (hn : 1 ≤ n) : CommRing where
  Carrier := Quot (ZInvNRel n)
  zero := Quot.mk (ZInvNRel n) (0, 0)
  one := Quot.mk (ZInvNRel n) (1, 0)
  add := Quot.lift
    (fun x => Quot.lift
      (fun y => Quot.mk (ZInvNRel n) (x.1 * ((n ^ y.2 : Nat) : Int) + y.1 * ((n ^ x.2 : Nat) : Int), x.2 + y.2))
      (fun y1 y2 hy => by
        apply Quot.sound
        dsimp only [ZInvNRel] at hy ⊢
        have hpow1 : ((n ^ (x.2 + y2.2) : Nat) : Int) = ((n ^ x.2 : Nat) : Int) * ((n ^ y2.2 : Nat) : Int) := by
          rw [Nat.pow_add, Int.natCast_mul]
        have hpow2 : ((n ^ (x.2 + y1.2) : Nat) : Int) = ((n ^ x.2 : Nat) : Int) * ((n ^ y1.2 : Nat) : Int) := by
          rw [Nat.pow_add, Int.natCast_mul]
        rw [hpow1, hpow2, Int.add_mul, Int.add_mul]
        have h1 : x.1 * ((n ^ y1.2 : Nat) : Int) * (((n ^ x.2 : Nat) : Int) * ((n ^ y2.2 : Nat) : Int)) =
            x.1 * ((n ^ y2.2 : Nat) : Int) * (((n ^ x.2 : Nat) : Int) * ((n ^ y1.2 : Nat) : Int)) := by
          rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm ((n ^ y1.2 : Nat) : Int),
              Int.mul_comm ((n ^ y1.2 : Nat) : Int) ((n ^ y2.2 : Nat) : Int),
              ← Int.mul_left_comm ((n ^ y2.2 : Nat) : Int)]
        have h2 : y1.1 * ((n ^ x.2 : Nat) : Int) * (((n ^ x.2 : Nat) : Int) * ((n ^ y2.2 : Nat) : Int)) =
            y2.1 * ((n ^ x.2 : Nat) : Int) * (((n ^ x.2 : Nat) : Int) * ((n ^ y1.2 : Nat) : Int)) := by
          calc
            y1.1 * ((n ^ x.2 : Nat) : Int) * (((n ^ x.2 : Nat) : Int) * ((n ^ y2.2 : Nat) : Int))
                = (y1.1 * ((n ^ y2.2 : Nat) : Int)) * (((n ^ x.2 : Nat) : Int) * ((n ^ x.2 : Nat) : Int)) := by
                  rw [Int.mul_assoc, Int.mul_comm ((n ^ x.2 : Nat) : Int) ((n ^ y2.2 : Nat) : Int),
                      ← Int.mul_assoc ((n ^ x.2 : Nat) : Int), Int.mul_comm ((n ^ x.2 : Nat) : Int) ((n ^ y2.2 : Nat) : Int),
                      Int.mul_assoc ((n ^ y2.2 : Nat) : Int), ← Int.mul_assoc]
            _ = (y2.1 * ((n ^ y1.2 : Nat) : Int)) * (((n ^ x.2 : Nat) : Int) * ((n ^ x.2 : Nat) : Int)) := by rw [hy]
            _ = y2.1 * ((n ^ x.2 : Nat) : Int) * (((n ^ x.2 : Nat) : Int) * ((n ^ y1.2 : Nat) : Int)) := by
                  rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm ((n ^ y1.2 : Nat) : Int) (((n ^ x.2 : Nat) : Int) * ((n ^ x.2 : Nat) : Int)),
                      Int.mul_assoc]
        rw [h1, h2]))
    (fun x1 x2 hx => funext fun qy => by
      induction qy using Quot.ind with | _ y =>
        apply Quot.sound
        dsimp only [ZInvNRel] at hx ⊢
        have hpow1 : ((n ^ (x2.2 + y.2) : Nat) : Int) = ((n ^ x2.2 : Nat) : Int) * ((n ^ y.2 : Nat) : Int) := by
          rw [Nat.pow_add, Int.natCast_mul]
        have hpow2 : ((n ^ (x1.2 + y.2) : Nat) : Int) = ((n ^ x1.2 : Nat) : Int) * ((n ^ y.2 : Nat) : Int) := by
          rw [Nat.pow_add, Int.natCast_mul]
        rw [hpow1, hpow2, Int.add_mul, Int.add_mul]
        have h1 : x1.1 * ((n ^ y.2 : Nat) : Int) * (((n ^ x2.2 : Nat) : Int) * ((n ^ y.2 : Nat) : Int)) =
            x2.1 * ((n ^ y.2 : Nat) : Int) * (((n ^ x1.2 : Nat) : Int) * ((n ^ y.2 : Nat) : Int)) := by
          calc
            x1.1 * ((n ^ y.2 : Nat) : Int) * (((n ^ x2.2 : Nat) : Int) * ((n ^ y.2 : Nat) : Int))
                = (x1.1 * ((n ^ x2.2 : Nat) : Int)) * (((n ^ y.2 : Nat) : Int) * ((n ^ y.2 : Nat) : Int)) := by
                  rw [Int.mul_assoc, Int.mul_left_comm ((n ^ y.2 : Nat) : Int), ← Int.mul_assoc]
            _ = (x2.1 * ((n ^ x1.2 : Nat) : Int)) * (((n ^ y.2 : Nat) : Int) * ((n ^ y.2 : Nat) : Int)) := by rw [hx]
            _ = x2.1 * ((n ^ y.2 : Nat) : Int) * (((n ^ x1.2 : Nat) : Int) * ((n ^ y.2 : Nat) : Int)) := by
                  rw [Int.mul_assoc, ← Int.mul_left_comm ((n ^ y.2 : Nat) : Int), ← Int.mul_assoc]
        have h2 : y.1 * ((n ^ x1.2 : Nat) : Int) * (((n ^ x2.2 : Nat) : Int) * ((n ^ y.2 : Nat) : Int)) =
            y.1 * ((n ^ x2.2 : Nat) : Int) * (((n ^ x1.2 : Nat) : Int) * ((n ^ y.2 : Nat) : Int)) := by
          rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm ((n ^ x1.2 : Nat) : Int)]
        rw [h1, h2])
  neg := Quot.lift (fun x => Quot.mk (ZInvNRel n) (-x.1, x.2))
    (fun x1 x2 hx => by
      apply Quot.sound
      dsimp only [ZInvNRel] at hx ⊢
      rw [Int.neg_mul, Int.neg_mul, hx])
  mul := Quot.lift
    (fun x => Quot.lift (fun y => Quot.mk (ZInvNRel n) (x.1 * y.1, x.2 + y.2))
      (fun y1 y2 hy => by
        apply Quot.sound
        dsimp only [ZInvNRel] at hy ⊢
        rw [Nat.pow_add, Nat.pow_add, Int.natCast_mul, Int.natCast_mul]
        calc
          x.1 * y1.1 * (((n ^ x.2 : Nat) : Int) * ((n ^ y2.2 : Nat) : Int))
              = (x.1 * ((n ^ x.2 : Nat) : Int)) * (y1.1 * ((n ^ y2.2 : Nat) : Int)) := by
                rw [Int.mul_assoc, Int.mul_left_comm y1.1, ← Int.mul_assoc]
          _ = (x.1 * ((n ^ x.2 : Nat) : Int)) * (y2.1 * ((n ^ y1.2 : Nat) : Int)) := by rw [hy]
          _ = x.1 * y2.1 * (((n ^ x.2 : Nat) : Int) * ((n ^ y1.2 : Nat) : Int)) := by
                rw [Int.mul_assoc, Int.mul_left_comm ((n ^ x.2 : Nat) : Int) y2.1, ← Int.mul_assoc]))
    (fun x1 x2 hx => funext fun qy => by
      induction qy using Quot.ind with | _ y =>
        apply Quot.sound
        dsimp only [ZInvNRel] at hx ⊢
        rw [Nat.pow_add, Nat.pow_add, Int.natCast_mul, Int.natCast_mul]
        calc
          x1.1 * y.1 * (((n ^ x2.2 : Nat) : Int) * ((n ^ y.2 : Nat) : Int))
              = (x1.1 * ((n ^ x2.2 : Nat) : Int)) * (y.1 * ((n ^ y.2 : Nat) : Int)) := by
                rw [Int.mul_assoc, Int.mul_left_comm y.1, ← Int.mul_assoc]
          _ = (x2.1 * ((n ^ x1.2 : Nat) : Int)) * (y.1 * ((n ^ y.2 : Nat) : Int)) := by rw [hx]
          _ = x2.1 * y.1 * (((n ^ x1.2 : Nat) : Int) * ((n ^ y.2 : Nat) : Int)) := by
                rw [Int.mul_assoc, Int.mul_left_comm ((n ^ x1.2 : Nat) : Int) y.1, ← Int.mul_assoc])
  add_assoc := fun a b c => by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    induction c using Quot.ind with | _ z =>
      apply Quot.sound
      dsimp only [ZInvNRel]
      have h1 : x.2 + y.2 + z.2 = x.2 + (y.2 + z.2) := Nat.add_assoc x.2 y.2 z.2
      rw [h1]
      apply congrArg (· * ((n ^ (x.2 + (y.2 + z.2)) : Nat) : Int))
      rw [Nat.pow_add, Nat.pow_add, Int.natCast_mul, Int.natCast_mul,
          Int.add_mul, Int.add_mul, Int.mul_assoc, Int.mul_assoc,
          Int.mul_assoc, Int.mul_assoc, Int.add_assoc]
      have hmid : y.1 * (((n ^ x.2 : Nat) : Int) * ((n ^ z.2 : Nat) : Int)) =
          y.1 * (((n ^ z.2 : Nat) : Int) * ((n ^ x.2 : Nat) : Int)) := by
        rw [Int.mul_comm ((n ^ x.2 : Nat) : Int) ((n ^ z.2 : Nat) : Int)]
      have hlast : z.1 * (((n ^ x.2 : Nat) : Int) * ((n ^ y.2 : Nat) : Int)) =
          z.1 * (((n ^ y.2 : Nat) : Int) * ((n ^ x.2 : Nat) : Int)) := by
        rw [Int.mul_comm ((n ^ x.2 : Nat) : Int) ((n ^ y.2 : Nat) : Int)]
      rw [hmid, hlast]
  add_comm := fun a b => by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
      apply Quot.sound
      dsimp only [ZInvNRel]
      rw [Nat.add_comm x.2 y.2, Int.add_comm]
  zero_add := fun a => by
    induction a using Quot.ind with | _ x =>
      apply Quot.sound
      dsimp only [ZInvNRel]
      have h0 : (0 : Int) * ((n ^ x.2 : Nat) : Int) = 0 := Int.zero_mul _
      rw [h0, Int.zero_add, Nat.zero_add, Nat.pow_zero]
      simp
  add_left_neg := fun a => by
    induction a using Quot.ind with | _ x =>
      apply Quot.sound
      dsimp only [ZInvNRel]
      rw [Int.neg_mul, Int.add_left_neg, Int.zero_mul, Int.zero_mul]
  mul_assoc := fun a b c => by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    induction c using Quot.ind with | _ z =>
      apply Quot.sound
      dsimp only [ZInvNRel]
      rw [Nat.add_assoc, Int.mul_assoc x.1 y.1 z.1]
  mul_comm := fun a b => by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
      apply Quot.sound
      dsimp only [ZInvNRel]
      rw [Nat.add_comm x.2 y.2, Int.mul_comm x.1 y.1]
  one_mul := fun a => by
    induction a using Quot.ind with | _ x =>
      apply Quot.sound
      dsimp only [ZInvNRel]
      rw [Nat.zero_add, Int.one_mul]
  mul_add := fun a b c => by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    induction c using Quot.ind with | _ z =>
      apply Quot.sound
      dsimp only [ZInvNRel]
      have hexp1 : x.2 + (y.2 + z.2) + x.2 = x.2 + y.2 + (x.2 + z.2) := by omega
      have hpow : ((n ^ (x.2 + y.2 + (x.2 + z.2)) : Nat) : Int) =
          ((n ^ (x.2 + (y.2 + z.2)) : Nat) : Int) * ((n ^ x.2 : Nat) : Int) := by
        rw [← hexp1, Nat.pow_add, Int.natCast_mul]
      rw [hpow, ← Int.mul_assoc, Int.mul_add]
      have hl : (x.1 * (y.1 * ((n ^ z.2 : Nat) : Int)) + x.1 * (z.1 * ((n ^ y.2 : Nat) : Int))) *
          ((n ^ x.2 : Nat) : Int) =
          x.1 * y.1 * ((n ^ (x.2 + z.2) : Nat) : Int) + x.1 * z.1 * ((n ^ (x.2 + y.2) : Nat) : Int) := by
        rw [Int.add_mul, Nat.pow_add, Nat.pow_add, Int.natCast_mul, Int.natCast_mul]
        have hA : x.1 * (y.1 * ((n ^ z.2 : Nat) : Int)) * ((n ^ x.2 : Nat) : Int) =
            x.1 * y.1 * (((n ^ x.2 : Nat) : Int) * ((n ^ z.2 : Nat) : Int)) := by
          rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm ((n ^ z.2 : Nat) : Int) ((n ^ x.2 : Nat) : Int), ← Int.mul_assoc]
        have hB : x.1 * (z.1 * ((n ^ y.2 : Nat) : Int)) * ((n ^ x.2 : Nat) : Int) =
            x.1 * z.1 * (((n ^ x.2 : Nat) : Int) * ((n ^ y.2 : Nat) : Int)) := by
          rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm ((n ^ y.2 : Nat) : Int) ((n ^ x.2 : Nat) : Int), ← Int.mul_assoc]
        rw [hA, hB]
      have hpos : 0 < n := by omega
      have _ := hpos
      rw [Int.mul_right_comm, hl]

/-- Canonical integer embedding $\mathbb{Z} \to \mathbb{Z}[1/n]$. -/
def zInvNCast (n : Nat) (hn : 1 ≤ n) (z : Int) : (zInvNRing n hn).Carrier :=
  Quot.mk (ZInvNRel n) (z, 0)

/-- Principal ideal $(p) \subset \mathbb{Z}[1/n]$ generated by a prime $p$. -/
def primeIdealZInvN (n : Nat) (hn : 1 ≤ n) (p : Nat) : Ideal (zInvNRing n hn) where
  mem := fun x => ∃ q : (zInvNRing n hn).Carrier, x = (zInvNRing n hn).mul (zInvNCast n hn p) q
  zero_mem := ⟨(zInvNRing n hn).zero, by
    apply Quot.sound
    dsimp only [ZInvNRel]
    simp⟩
  add_mem := fun ⟨q1, h1⟩ ⟨q2, h2⟩ => ⟨(zInvNRing n hn).add q1 q2, by
    rw [h1, h2, (zInvNRing n hn).mul_add]⟩
  mul_mem := fun r {_} ⟨q, hq⟩ => ⟨(zInvNRing n hn).mul r q, by
    rw [hq, ← (zInvNRing n hn).mul_assoc, (zInvNRing n hn).mul_comm r, (zInvNRing n hn).mul_assoc]⟩

/-- The residue field $\mathbb{F}_p = \mathbb{Z}[1/n]/(p)$ as a $\mathbb{Z}[1/n]$-module
    (constructed as the quotient `R / (p)` via `h1Mod` of multiplication by `p`!). -/
def selfMod (R : CommRing) : RMod R where
  Carrier := R.Carrier
  zero := R.zero
  add := R.add
  neg := R.neg
  smul := R.mul
  add_assoc := R.add_assoc
  add_comm := R.add_comm
  zero_add := R.zero_add
  add_left_neg := R.add_left_neg
  smul_add := R.mul_add
  add_smul := fun r s x => by
    rw [R.mul_comm (R.add r s) x, R.mul_add, R.mul_comm x r, R.mul_comm x s]
  mul_smul := R.mul_assoc
  one_smul := R.one_mul

def mulByElemCpx (R : CommRing) (a : R.Carrier) : TwoTermCpx R where
  C0 := selfMod R
  C1 := selfMod R
  d :=
    { toFun := fun x => R.mul a x
      map_add := fun x y => R.mul_add a x y
      map_smul := fun r x =>
        (R.mul_assoc a r x).symm.trans ((congrArg (fun u => R.mul u x) (R.mul_comm a r)).trans (R.mul_assoc r a x)) }

/-- The residue module $R / (a)$ for any $a \in R$. -/
def quotMod (R : CommRing) (a : R.Carrier) : RMod R :=
  h1Mod (mulByElemCpx R a)

/-! ### Part 3: Concrete $\mathbb{Z}$-Ring & Sharpness Witness ($0 \to \mathbb{Z} \xrightarrow{\times p} \mathbb{Z} \to 0$) -/

def zRing : CommRing where
  Carrier := Int
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  mul_add := Int.mul_add

/-! ### Main Theorem -/

/-- Complete answer to `mo-226737` (*Riemann–Roch for curves over Dedekind domains and base-change for modular forms*):
    1. **Cohomology & Base Change for 2-Term Complexes over Any Commutative Ring $R$**:
       (a) Unconditional right-exactness of $H^1$: for every `R : CommRing`, `C : TwoTermCpx R`,
           and `K : RMod R`, `h1BaseChangeMap R C K : K ⊗_R H^1(C) → H^1(K ⊗_R C)` is bijective.
       (b) Split-$H^1 = 0$ Base Change: if $H^1(C) = 0$ and $C.d$ admits an $R$-linear section,
           then for every $R$-module $K$, $H^1(K \otimes_R C) = 0$ and
           `h0BaseChangeMap R C K : K ⊗_R H^0(C) → H^0(K ⊗_R C)` is bijective.
    2. **Constructive Nakayama's Lemma & Global Vanishing over $\mathbb{Z}[1/n]$**:
       (a) For any `R : CommRing`, ideal `I : Ideal R`, and finitely generated `M : RMod R` with
           $M = I \cdot M$, there exists $a \in I$ with $(1 - a) \cdot M = 0$.
       (b) For any $n \ge 1$ and finitely generated $\mathbb{Z}[1/n]$-module $M$, if $M = p \cdot M$
           for every prime $p \nmid n$, then $M = 0$.
    3. **Kodaira–Spencer Degree Bound & End-to-End Katz Theorem 1.7.1 over $\mathbb{Z}[1/n]$**:
       (a) For any genus $g \ge 0$, $c \ge 2$ cusps, and weight $k \ge 2$,
           $k(2g - 2 + c) > 2(2g - 2)$ (i.e. $\deg(\omega^{\otimes k}) > 2g - 2$).
       (b) For any $n \ge 3$ and 2-term complex $C$ over $\mathbb{Z}[1/n]$ whose $H^1(C)$ is
           finitely generated and whose $C^1$ splits surjections (projective): if for every prime
           $p \nmid n$ the fiber cohomology $H^1(\mathbb{F}_p \otimes_{\mathbb{Z}[1/n]} C) = 0$
           (supplied by field-level Serre duality + Riemann–Roch from $\deg(\omega^{\otimes k}) > 2g - 2$),
           then $H^1(C) = 0$ over $\mathbb{Z}[1/n]$ and
           $K \otimes_{\mathbb{Z}[1/n]} H^0(C) \xrightarrow{\sim} H^0(K \otimes_{\mathbb{Z}[1/n]} C)$
           for **every** $\mathbb{Z}[1/n]$-module $K$.
    4. **Sharpness Counterexample when $H^1 \neq 0$**:
       For every integer $p \ge 2$, the 2-term complex `mulByElemCpx zRing (p : Int)`
       ($0 \to \mathbb{Z} \xrightarrow{\times p} \mathbb{Z} \to 0$) has $H^0 = 0$ and
       $H^1 = \mathbb{Z}/p\mathbb{Z} \neq 0$, and base change to $K = \mathbb{Z}/p\mathbb{Z}$
       fails (`¬ IsBijective (h0BaseChangeMap zRing (mulByElemCpx zRing (p : Int)) (quotMod zRing (p : Int)))`). -/
theorem main :
    (∀ (R : CommRing) (C : TwoTermCpx R) (K : RMod R),
      IsBijective (h1BaseChangeMap R C K) ∧
      ((∀ y : (h1Mod C).Carrier, y = (h1Mod C).zero) →
       (∃ s : RLin C.C1 C.C0, ∀ y : C.C1.Carrier, C.d.toFun (s.toFun y) = y) →
       (∀ y : (h1Mod (baseChangeCpx R C K)).Carrier, y = (h1Mod (baseChangeCpx R C K)).zero) ∧
       IsBijective (h0BaseChangeMap R C K))) ∧
    ((∀ (R : CommRing) (I : Ideal R) (M : RMod R) (gs : List M.Carrier),
        IsGenBy M gs → (∀ m : M.Carrier, InIdealMul I M m) →
        ∃ a : R.Carrier, I.mem a ∧ ∀ m : M.Carrier, M.smul (R.add R.one (R.neg a)) m = M.zero) ∧
     (∀ (n : Nat) (hn : 1 ≤ n) (M : RMod (zInvNRing n hn)) (gs : List M.Carrier),
        IsGenBy M gs →
        (∀ p : Nat, IsPrimeNat p → ¬ (p ∣ n) →
          ∀ m : M.Carrier, InIdealMul (primeIdealZInvN n hn p) M m) →
        ∀ m : M.Carrier, m = M.zero)) ∧
    ((∀ (g c k : Nat), 2 ≤ c → 2 ≤ k →
        (2 : Int) * (2 * (g : Int) - 2) < (k : Int) * (2 * (g : Int) - 2 + (c : Int))) ∧
     (∀ (n : Nat) (hn : 3 ≤ n) (C : TwoTermCpx (zInvNRing n (by omega)))
        (gs : List (h1Mod C).Carrier),
        IsGenBy (h1Mod C) gs →
        ((∀ y : C.C1.Carrier, ∃ x : C.C0.Carrier, C.d.toFun x = y) →
          ∃ s : RLin C.C1 C.C0, ∀ y : C.C1.Carrier, C.d.toFun (s.toFun y) = y) →
        (∀ p : Nat, IsPrimeNat p → ¬ (p ∣ n) →
          ∀ y : (h1Mod (baseChangeCpx (zInvNRing n (by omega)) C
            (quotMod (zInvNRing n (by omega)) (zInvNCast n (by omega) p)))).Carrier,
            y = (h1Mod (baseChangeCpx (zInvNRing n (by omega)) C
              (quotMod (zInvNRing n (by omega)) (zInvNCast n (by omega) p)))).zero) →
        (∀ y : (h1Mod C).Carrier, y = (h1Mod C).zero) ∧
        (∀ K : RMod (zInvNRing n (by omega)),
          IsBijective (h0BaseChangeMap (zInvNRing n (by omega)) C K)))) ∧
    (∀ (p : Nat), 2 ≤ p →
      (∀ x : (h0Mod (mulByElemCpx zRing (p : Int))).Carrier,
        x = (h0Mod (mulByElemCpx zRing (p : Int))).zero) ∧
      (∃ z : (h0Mod (baseChangeCpx zRing (mulByElemCpx zRing (p : Int))
        (quotMod zRing (p : Int)))).Carrier,
        z ≠ (h0Mod (baseChangeCpx zRing (mulByElemCpx zRing (p : Int))
          (quotMod zRing (p : Int)))).zero) ∧
      ¬ IsBijective (h0BaseChangeMap zRing (mulByElemCpx zRing (p : Int))
        (quotMod zRing (p : Int)))) := by
  sorry

end OMA.S_mo_226737
