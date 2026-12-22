import Mathlib.Init

/-!
# MathOverflow 378346: Sheaf cohomology on the formal completion of $\mathbb{P}^1_k$ at its north pole

We formalize the complete mathematical explanation of why, for any field $k$ and any
quasi-coherent (in particular, coherent) sheaf $\mathcal{F}$ on $\mathbb{P}^1_k$, the
Zariski Čech complex
$$C(\mathcal{F}) := \bigl[\mathcal{F}(\operatorname{Spec} k[x]) \oplus \mathcal{F}(\operatorname{Spec} k[t])
  \xrightarrow{(m_-, m_+) \mapsto \phi(m_-) - m_+} \mathcal{F}(\operatorname{Spec} k[t, t^{-1}])\bigr]$$
(where $t = x^{-1}$) is canonically quasi-isomorphic to the formal-completion complex
$$C_{\mathrm{for}}(\mathcal{F}) := \bigl[\mathcal{F}(\operatorname{Spec} k[x]) \oplus \mathcal{F}(\operatorname{Spec} k[[t]])
  \xrightarrow{(m_-, u) \mapsto \phi(m_-) - u} \mathcal{F}(\operatorname{Spec} k((t)))\bigr],$$
together with the resolution of the EDIT regarding the fpqc cover
$\{\operatorname{Spec} k[x] \to \mathbb{P}^1_k,\ \operatorname{Spec} k[[t]] \to \mathbb{P}^1_k\}$:

1. **Beauville-Laszlo / Milnor formal excision & flatness**:
   - The ring-level excision sequence $0 \to k[t] \to k[[t]] \oplus k[t, t^{-1}] \to k((t)) \to 0$
     is exact.
   - Both $k[[t]]$ and $k((t))$ are flat over $k[t]$.
   - Consequently, for every $k[t]$-module $M$, the base-changed excision sequence
     $0 \to M \to (M \otimes_{k[t]} k[[t]]) \oplus (M \otimes_{k[t]} k[t, t^{-1}]) \to M \otimes_{k[t]} k((t)) \to 0$
     is exact.
2. **Zariski-to-formal quasi-isomorphism on $\mathbb{P}^1_k$**:
   For every quasi-coherent sheaf $\mathcal{F}$ on $\mathbb{P}^1_k$, the canonical comparison map
   $C(\mathcal{F}) \to C_{\mathrm{for}}(\mathcal{F})$ is a chain map inducing bijections on both
   $H^0$ (kernels) and $H^1$ (cokernels).
3. **EDIT Part A (Fiber product IS $\operatorname{Spec} k((t))$)**:
   The canonical multiplication map $k[[t]] \otimes_{k[t]} k[t, t^{-1}] \to k((t))$ is a bijection,
   so $\operatorname{Spec} k[[x^{-1}]] \times_{\mathbb{P}^1_k} \operatorname{Spec} k[x] \cong
   \operatorname{Spec} k((x^{-1}))$ actually holds.
4. **EDIT Part B (Self-intersection is nontrivial, so $C_{\mathrm{for}}$ is not the fpqc Čech complex)**:
   The multiplication map $k[[t]] \otimes_{k[t]} k[[t]] \to k[[t]]$ is not injective
   (witnessed by $f \otimes 1 - 1 \otimes f \ne 0$ for the lacunary power series
   $f(t) = \sum_{n \ge 0} t^{n^2} \notin k(t)$), showing that $\operatorname{Spec} k[[t]] \to \mathbb{P}^1_k$
   is not a monomorphism and the fpqc Čech nerve has nontrivial higher self-intersections.
-/

namespace OMA.S_mo_378346

/-! ## 1. Commutative rings, fields, modules, and tensor products -/

structure CRing where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

structure FieldK extends CRing where
  inv : Carrier → Carrier
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one

structure RingHom (R S : CRing) where
  toFun : R.Carrier → S.Carrier
  map_zero : toFun R.zero = S.zero
  map_one : toFun R.one = S.one
  map_add : ∀ a b, toFun (R.add a b) = S.add (toFun a) (toFun b)
  map_mul : ∀ a b, toFun (R.mul a b) = S.mul (toFun a) (toFun b)

structure RMod (R : CRing) where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : R.Carrier → Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_comm : ∀ x y, add x y = add y x
  add_left_neg : ∀ x, add (neg x) x = zero
  one_smul : ∀ x, smul R.one x = x
  mul_smul : ∀ r s x, smul (R.mul r s) x = smul r (smul s x)
  smul_add : ∀ r x y, smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ r s x, smul (R.add r s) x = add (smul r x) (smul s x)

structure RModHom {R : CRing} (M N : RMod R) where
  toFun : M.Carrier → N.Carrier
  map_add : ∀ x y, toFun (M.add x y) = N.add (toFun x) (toFun y)
  map_smul : ∀ r x, toFun (M.smul r x) = N.smul r (toFun x)

abbrev ringAsMod {R S : CRing} (f : RingHom R S) : RMod R where
  Carrier := S.Carrier
  zero := S.zero
  add := S.add
  neg := S.neg
  smul := fun r s => S.mul (f.toFun r) s
  add_assoc := S.add_assoc
  zero_add := S.zero_add
  add_comm := S.add_comm
  add_left_neg := S.add_left_neg
  one_smul := fun x => by rw [f.map_one, S.one_mul]
  mul_smul := fun r s x => by rw [f.map_mul, S.mul_assoc]
  smul_add := fun r x y => S.left_distrib (f.toFun r) x y
  add_smul := fun r s x => by
    rw [f.map_add, S.mul_comm, S.left_distrib, S.mul_comm x (f.toFun r), S.mul_comm x (f.toFun s)]

def quotLift₂ {α β γ : Type} {ra : α → α → Prop} {rb : β → β → Prop}
    (f : α → β → γ)
    (hr : ∀ a b1 b2, rb b1 b2 → f a b1 = f a b2)
    (hl : ∀ a1 a2 b, ra a1 a2 → f a1 b = f a2 b) :
    Quot ra → Quot rb → γ :=
  Quot.lift
    (fun a => Quot.lift (f a) (hr a))
    (fun a1 a2 ha => funext (fun q => by
      induction q using Quot.ind with
      | _ b => exact hl a1 a2 b ha))

/-- Formal finite sums of pure tensors `m ⊗ n`, modulo `R`-bilinearity. -/
inductive TensorRel (R : CRing) (M N : RMod R) :
    List (M.Carrier × N.Carrier) → List (M.Carrier × N.Carrier) → Prop where
  | refl (l) : TensorRel R M N l l
  | symm {l1 l2} : TensorRel R M N l1 l2 → TensorRel R M N l2 l1
  | trans {l1 l2 l3} : TensorRel R M N l1 l2 → TensorRel R M N l2 l3 → TensorRel R M N l1 l3
  | app {l1 l2 r1 r2} :
      TensorRel R M N l1 l2 → TensorRel R M N r1 r2 → TensorRel R M N (l1 ++ r1) (l2 ++ r2)
  | swap (a b) : TensorRel R M N [a, b] [b, a]
  | add_left (m1 m2 n) : TensorRel R M N [(M.add m1 m2, n)] [(m1, n), (m2, n)]
  | add_right (m n1 n2) : TensorRel R M N [(m, N.add n1 n2)] [(m, n1), (m, n2)]
  | smul_mid (r m n) : TensorRel R M N [(M.smul r m, n)] [(m, N.smul r n)]
  | zero_left (n) : TensorRel R M N [(M.zero, n)] []
  | zero_right (m) : TensorRel R M N [(m, N.zero)] []

abbrev TensorProd (R : CRing) (M N : RMod R) : Type :=
  Quot (TensorRel R M N)

def tmk {R : CRing} {M N : RMod R} (m : M.Carrier) (n : N.Carrier) : TensorProd R M N :=
  Quot.mk (TensorRel R M N) [(m, n)]

def tensorAdd {R : CRing} {M N : RMod R} :
    TensorProd R M N → TensorProd R M N → TensorProd R M N :=
  quotLift₂
    (fun l1 l2 => Quot.mk (TensorRel R M N) (l1 ++ l2))
    (fun l1 _ _ h => Quot.sound (TensorRel.app (TensorRel.refl l1) h))
    (fun _ _ l3 h => Quot.sound (TensorRel.app h (TensorRel.refl l3)))

def tensorSmul {R : CRing} {M N : RMod R} (r : R.Carrier) :
    TensorProd R M N → TensorProd R M N :=
  Quot.lift
    (fun l => Quot.mk (TensorRel R M N) (l.map (fun p => (M.smul r p.1, p.2))))
    (fun l1 l2 h => by
      have hsmul_zero : M.smul r M.zero = M.zero := by
        have h1 : M.add (M.smul r M.zero) (M.smul r M.zero) = M.smul r M.zero := by
          rw [← M.smul_add, M.zero_add]
        have h2 := congrArg (M.add (M.neg (M.smul r M.zero))) h1
        rw [← M.add_assoc, M.add_left_neg, M.zero_add] at h2
        exact h2
      induction h with
      | refl _ => rfl
      | symm _ ih => exact ih.symm
      | trans _ _ ih1 ih2 => exact ih1.trans ih2
      | app _ _ ih1 ih2 =>
        simp only [List.map_append]
        change tensorAdd (Quot.mk _ _) (Quot.mk _ _) = tensorAdd (Quot.mk _ _) (Quot.mk _ _)
        exact (congrArg (fun u => tensorAdd u _) ih1).trans (congrArg (tensorAdd _) ih2)
      | swap a b =>
        exact Quot.sound (TensorRel.swap (M.smul r a.1, a.2) (M.smul r b.1, b.2))
      | add_left m1 m2 n =>
        simp only [List.map_cons, List.map_nil, M.smul_add]
        exact Quot.sound (TensorRel.add_left (M.smul r m1) (M.smul r m2) n)
      | add_right m n1 n2 =>
        simp only [List.map_cons, List.map_nil]
        exact Quot.sound (TensorRel.add_right (M.smul r m) n1 n2)
      | smul_mid s m n =>
        simp only [List.map_cons, List.map_nil]
        rw [← M.mul_smul, R.mul_comm r s, M.mul_smul]
        exact Quot.sound (TensorRel.smul_mid s (M.smul r m) n)
      | zero_left n =>
        simp only [List.map_cons, List.map_nil, hsmul_zero]
        exact Quot.sound (TensorRel.zero_left n)
      | zero_right m =>
        simp only [List.map_cons, List.map_nil]
        exact Quot.sound (TensorRel.zero_right (M.smul r m)))

def tensorMod (R : CRing) (M N : RMod R) : RMod R where
  Carrier := TensorProd R M N
  zero := Quot.mk (TensorRel R M N) []
  add := tensorAdd
  neg := tensorSmul (R.neg R.one)
  smul := tensorSmul
  add_assoc := fun x y z => by
    induction x using Quot.ind with | _ l1 =>
    induction y using Quot.ind with | _ l2 =>
    induction z using Quot.ind with | _ l3 =>
    change Quot.mk _ ((l1 ++ l2) ++ l3) = Quot.mk _ (l1 ++ (l2 ++ l3))
    rw [List.append_assoc]
  zero_add := fun x => by
    induction x using Quot.ind with | _ l =>
    change Quot.mk _ ([] ++ l) = Quot.mk _ l
    rfl
  add_comm := fun x y => by
    have hcons : ∀ (a : M.Carrier × N.Carrier) (l : List (M.Carrier × N.Carrier)),
        Quot.mk (TensorRel R M N) (a :: l) = Quot.mk (TensorRel R M N) (l ++ [a]) := by
      intro a l
      induction l with
      | nil => rfl
      | cons b t ih =>
        have h1 : Quot.mk (TensorRel R M N) (a :: b :: t) =
            Quot.mk (TensorRel R M N) (b :: a :: t) :=
          Quot.sound (TensorRel.app (TensorRel.swap a b) (TensorRel.refl t))
        have h2 : tensorAdd (Quot.mk (TensorRel R M N) [b]) (Quot.mk (TensorRel R M N) (a :: t)) =
            tensorAdd (Quot.mk (TensorRel R M N) [b]) (Quot.mk (TensorRel R M N) (t ++ [a])) :=
          congrArg (tensorAdd (Quot.mk (TensorRel R M N) [b])) ih
        exact h1.trans h2
    induction x using Quot.ind with | _ l1 =>
    induction y using Quot.ind with | _ l2 =>
    change Quot.mk (TensorRel R M N) (l1 ++ l2) = Quot.mk (TensorRel R M N) (l2 ++ l1)
    induction l1 with
    | nil => simp only [List.nil_append, List.append_nil]
    | cons a t ih =>
      calc Quot.mk (TensorRel R M N) ((a :: t) ++ l2)
          = Quot.mk (TensorRel R M N) (a :: (t ++ l2)) := rfl
        _ = Quot.mk (TensorRel R M N) ((t ++ l2) ++ [a]) := hcons a (t ++ l2)
        _ = tensorAdd (Quot.mk (TensorRel R M N) (t ++ l2)) (Quot.mk (TensorRel R M N) [a]) := rfl
        _ = tensorAdd (Quot.mk (TensorRel R M N) (l2 ++ t)) (Quot.mk (TensorRel R M N) [a]) :=
            congrArg (fun u => tensorAdd u (Quot.mk (TensorRel R M N) [a])) ih
        _ = Quot.mk (TensorRel R M N) (l2 ++ (t ++ [a])) := by
            change Quot.mk _ ((l2 ++ t) ++ [a]) = Quot.mk _ (l2 ++ (t ++ [a]))
            rw [List.append_assoc]
        _ = tensorAdd (Quot.mk (TensorRel R M N) l2) (Quot.mk (TensorRel R M N) (t ++ [a])) := rfl
        _ = tensorAdd (Quot.mk (TensorRel R M N) l2) (Quot.mk (TensorRel R M N) (a :: t)) :=
            congrArg (tensorAdd (Quot.mk (TensorRel R M N) l2)) (hcons a t).symm
        _ = Quot.mk (TensorRel R M N) (l2 ++ (a :: t)) := rfl
  add_left_neg := fun x => by
    have hzero_smul : ∀ m : M.Carrier, M.smul R.zero m = M.zero := by
      intro m
      have h1 : M.add (M.smul R.zero m) (M.smul R.zero m) = M.smul R.zero m := by
        rw [← M.add_smul, R.zero_add]
      have h2 := congrArg (M.add (M.neg (M.smul R.zero m))) h1
      rw [← M.add_assoc, M.add_left_neg, M.zero_add] at h2
      exact h2
    induction x using Quot.ind with | _ l =>
    induction l with
    | nil => rfl
    | cons p t ih =>
      have hpair : tensorAdd (tmk (M.smul (R.neg R.one) p.1) p.2) (tmk p.1 p.2) =
          Quot.mk (TensorRel R M N) [] := by
        calc tensorAdd (tmk (M.smul (R.neg R.one) p.1) p.2) (tmk p.1 p.2)
            = tmk (M.add (M.smul (R.neg R.one) p.1) p.1) p.2 :=
              (Quot.sound (TensorRel.add_left (M.smul (R.neg R.one) p.1) p.1 p.2)).symm
          _ = tmk (M.add (M.smul (R.neg R.one) p.1) (M.smul R.one p.1)) p.2 := by
              rw [M.one_smul]
          _ = tmk (M.smul (R.add (R.neg R.one) R.one) p.1) p.2 := by
              rw [← M.add_smul]
          _ = tmk (M.smul R.zero p.1) p.2 := by rw [R.add_left_neg]
          _ = tmk M.zero p.2 := by rw [hzero_smul]
          _ = Quot.mk (TensorRel R M N) [] := Quot.sound (TensorRel.zero_left p.2)
      have hswap : ∀ a b c d : TensorProd R M N,
          tensorAdd (tensorAdd a b) (tensorAdd c d) =
          tensorAdd (tensorAdd a c) (tensorAdd b d) := by
        intro a b c d
        induction a using Quot.ind with | _ la =>
        induction b using Quot.ind with | _ lb =>
        induction c using Quot.ind with | _ lc =>
        induction d using Quot.ind with | _ ld =>
        have hbc : Quot.mk (TensorRel R M N) (lb ++ lc) = Quot.mk (TensorRel R M N) (lc ++ lb) := by
          have hcons2 : ∀ (q : M.Carrier × N.Carrier) (ls : List (M.Carrier × N.Carrier)),
              Quot.mk (TensorRel R M N) (q :: ls) = Quot.mk (TensorRel R M N) (ls ++ [q]) := by
            intro q ls
            induction ls with
            | nil => rfl
            | cons r0 rs ihr =>
              exact (Quot.sound (TensorRel.app (TensorRel.swap q r0) (TensorRel.refl rs))).trans
                (congrArg (tensorAdd (Quot.mk (TensorRel R M N) [r0])) ihr)
          induction lb with
          | nil => simp only [List.nil_append, List.append_nil]
          | cons q qs ihq =>
            calc Quot.mk (TensorRel R M N) ((q :: qs) ++ lc)
                = Quot.mk (TensorRel R M N) ((qs ++ lc) ++ [q]) := hcons2 q (qs ++ lc)
              _ = tensorAdd (Quot.mk (TensorRel R M N) (lc ++ qs)) (Quot.mk (TensorRel R M N) [q]) :=
                  congrArg (fun u => tensorAdd u (Quot.mk (TensorRel R M N) [q])) ihq
              _ = Quot.mk (TensorRel R M N) (lc ++ (qs ++ [q])) := by
                  change Quot.mk _ ((lc ++ qs) ++ [q]) = Quot.mk _ (lc ++ (qs ++ [q]))
                  rw [List.append_assoc]
              _ = tensorAdd (Quot.mk (TensorRel R M N) lc) (Quot.mk (TensorRel R M N) (q :: qs)) :=
                  congrArg (tensorAdd (Quot.mk (TensorRel R M N) lc)) (hcons2 q qs).symm
        calc tensorAdd (tensorAdd (Quot.mk _ la) (Quot.mk _ lb)) (tensorAdd (Quot.mk _ lc) (Quot.mk _ ld))
            = tensorAdd (Quot.mk _ la) (tensorAdd (tensorAdd (Quot.mk _ lb) (Quot.mk _ lc)) (Quot.mk _ ld)) := by
              change Quot.mk _ ((la ++ lb) ++ (lc ++ ld)) = Quot.mk _ (la ++ ((lb ++ lc) ++ ld))
              simp only [List.append_assoc]
          _ = tensorAdd (Quot.mk _ la) (tensorAdd (tensorAdd (Quot.mk _ lc) (Quot.mk _ lb)) (Quot.mk _ ld)) := by
              exact congrArg (tensorAdd (Quot.mk _ la)) (congrArg (fun u => tensorAdd u (Quot.mk _ ld)) hbc)
          _ = tensorAdd (tensorAdd (Quot.mk _ la) (Quot.mk _ lc)) (tensorAdd (Quot.mk _ lb) (Quot.mk _ ld)) := by
              change Quot.mk _ (la ++ ((lc ++ lb) ++ ld)) = Quot.mk _ ((la ++ lc) ++ (lb ++ ld))
              simp only [List.append_assoc]
      change tensorAdd
        (tensorAdd (tmk (M.smul (R.neg R.one) p.1) p.2) (tensorSmul (R.neg R.one) (Quot.mk _ t)))
        (tensorAdd (tmk p.1 p.2) (Quot.mk _ t)) = Quot.mk _ []
      rw [hswap, hpair, ih]
      rfl
  one_smul := fun x => by
    induction x using Quot.ind with | _ l =>
    change Quot.mk _ (l.map (fun p => (M.smul R.one p.1, p.2))) = Quot.mk _ l
    have hmap : l.map (fun p => (M.smul R.one p.1, p.2)) = l := by
      induction l with
      | nil => rfl
      | cons p t ih => rw [List.map_cons, M.one_smul, ih]
    rw [hmap]
  mul_smul := fun r s x => by
    induction x using Quot.ind with | _ l =>
    change Quot.mk _ (l.map (fun p => (M.smul (R.mul r s) p.1, p.2))) =
      Quot.mk _ ((l.map (fun p => (M.smul s p.1, p.2))).map (fun p => (M.smul r p.1, p.2)))
    rw [List.map_map]
    have hmap : l.map (fun p => (M.smul (R.mul r s) p.1, p.2)) =
        l.map ((fun p => (M.smul r p.1, p.2)) ∘ (fun p => (M.smul s p.1, p.2))) := by
      induction l with
      | nil => rfl
      | cons p t ih => rw [List.map_cons, List.map_cons, Function.comp_apply, M.mul_smul, ih]
    rw [hmap]
  smul_add := fun r x y => by
    induction x using Quot.ind with | _ l1 =>
    induction y using Quot.ind with | _ l2 =>
    change Quot.mk _ ((l1 ++ l2).map _) = Quot.mk _ (l1.map _ ++ l2.map _)
    rw [List.map_append]
  add_smul := fun r s x => by
    induction x using Quot.ind with | _ l =>
    induction l with
    | nil => rfl
    | cons p t ih =>
      have hhead : tmk (M.smul (R.add r s) p.1) p.2 =
          tensorAdd (tmk (M.smul r p.1) p.2) (tmk (M.smul s p.1) p.2) := by
        rw [M.add_smul]
        exact Quot.sound (TensorRel.add_left (M.smul r p.1) (M.smul s p.1) p.2)
      have hcomm : ∀ a b : TensorProd R M N, tensorAdd a b = tensorAdd b a := by
        intro a b
        have hcons2 : ∀ (q : M.Carrier × N.Carrier) (ls : List (M.Carrier × N.Carrier)),
            Quot.mk (TensorRel R M N) (q :: ls) = Quot.mk (TensorRel R M N) (ls ++ [q]) := by
          intro q ls
          induction ls with
          | nil => rfl
          | cons r0 rs ihr =>
            exact (Quot.sound (TensorRel.app (TensorRel.swap q r0) (TensorRel.refl rs))).trans
              (congrArg (tensorAdd (Quot.mk (TensorRel R M N) [r0])) ihr)
        induction a using Quot.ind with | _ la =>
        induction b using Quot.ind with | _ lb =>
        induction la with
        | nil => simp only [tensorAdd, quotLift₂, List.nil_append, List.append_nil]
        | cons q qs ihq =>
          calc tensorAdd (Quot.mk _ (q :: qs)) (Quot.mk _ lb)
              = Quot.mk _ ((qs ++ lb) ++ [q]) := hcons2 q (qs ++ lb)
            _ = tensorAdd (Quot.mk _ (lb ++ qs)) (Quot.mk _ [q]) :=
                congrArg (fun u => tensorAdd u (Quot.mk _ [q])) ihq
            _ = Quot.mk _ (lb ++ (qs ++ [q])) := by
                change Quot.mk _ ((lb ++ qs) ++ [q]) = Quot.mk _ (lb ++ (qs ++ [q]))
                rw [List.append_assoc]
            _ = tensorAdd (Quot.mk _ lb) (Quot.mk _ (q :: qs)) :=
                congrArg (tensorAdd (Quot.mk _ lb)) (hcons2 q qs).symm
      have hassoc : ∀ a b c : TensorProd R M N,
          tensorAdd (tensorAdd a b) c = tensorAdd a (tensorAdd b c) := by
        intro a b c
        induction a using Quot.ind with | _ la =>
        induction b using Quot.ind with | _ lb =>
        induction c using Quot.ind with | _ lc =>
        change Quot.mk _ ((la ++ lb) ++ lc) = Quot.mk _ (la ++ (lb ++ lc))
        rw [List.append_assoc]
      change tensorAdd (tmk (M.smul (R.add r s) p.1) p.2) (tensorSmul (R.add r s) (Quot.mk _ t)) =
        tensorAdd (tensorAdd (tmk (M.smul r p.1) p.2) (tensorSmul r (Quot.mk _ t)))
                  (tensorAdd (tmk (M.smul s p.1) p.2) (tensorSmul s (Quot.mk _ t)))
      rw [hhead, ih]
      rw [hassoc, hassoc, ← hassoc (tmk (M.smul s p.1) p.2) (tensorSmul r (Quot.mk _ t)),
          hcomm (tmk (M.smul s p.1) p.2) (tensorSmul r (Quot.mk _ t)), hassoc, ← hassoc]

def tensorMap {R : CRing} {M1 M2 N1 N2 : RMod R}
    (f : RModHom M1 M2) (g : RModHom N1 N2) :
    RModHom (tensorMod R M1 N1) (tensorMod R M2 N2) where
  toFun := Quot.lift
    (fun l => Quot.mk (TensorRel R M2 N2) (l.map (fun p => (f.toFun p.1, g.toFun p.2))))
    (fun l1 l2 h => by
      have hf0 : f.toFun M1.zero = M2.zero := by
        have h1 : M2.add (f.toFun M1.zero) (f.toFun M1.zero) = f.toFun M1.zero := by
          rw [← f.map_add, M1.zero_add]
        have h2 := congrArg (M2.add (M2.neg (f.toFun M1.zero))) h1
        rw [← M2.add_assoc, M2.add_left_neg, M2.zero_add] at h2
        exact h2
      have hg0 : g.toFun N1.zero = N2.zero := by
        have h1 : N2.add (g.toFun N1.zero) (g.toFun N1.zero) = g.toFun N1.zero := by
          rw [← g.map_add, N1.zero_add]
        have h2 := congrArg (N2.add (N2.neg (g.toFun N1.zero))) h1
        rw [← N2.add_assoc, N2.add_left_neg, N2.zero_add] at h2
        exact h2
      induction h with
      | refl _ => rfl
      | symm _ ih => exact ih.symm
      | trans _ _ ih1 ih2 => exact ih1.trans ih2
      | app _ _ ih1 ih2 =>
        simp only [List.map_append]
        change tensorAdd (Quot.mk _ _) (Quot.mk _ _) = tensorAdd (Quot.mk _ _) (Quot.mk _ _)
        exact (congrArg (fun u => tensorAdd u _) ih1).trans (congrArg (tensorAdd _) ih2)
      | swap a b =>
        exact Quot.sound (TensorRel.swap (f.toFun a.1, g.toFun a.2) (f.toFun b.1, g.toFun b.2))
      | add_left m1 m2 n =>
        simp only [List.map_cons, List.map_nil, f.map_add]
        exact Quot.sound (TensorRel.add_left (f.toFun m1) (f.toFun m2) (g.toFun n))
      | add_right m n1 n2 =>
        simp only [List.map_cons, List.map_nil, g.map_add]
        exact Quot.sound (TensorRel.add_right (f.toFun m) (g.toFun n1) (g.toFun n2))
      | smul_mid r m n =>
        simp only [List.map_cons, List.map_nil, f.map_smul, g.map_smul]
        exact Quot.sound (TensorRel.smul_mid r (f.toFun m) (g.toFun n))
      | zero_left n =>
        simp only [List.map_cons, List.map_nil, hf0]
        exact Quot.sound (TensorRel.zero_left (g.toFun n))
      | zero_right m =>
        simp only [List.map_cons, List.map_nil, hg0]
        exact Quot.sound (TensorRel.zero_right (f.toFun m)))
  map_add := fun x y => by
    induction x using Quot.ind with | _ l1 =>
    induction y using Quot.ind with | _ l2 =>
    change Quot.mk _ ((l1 ++ l2).map _) = Quot.mk _ (l1.map _ ++ l2.map _)
    rw [List.map_append]
  map_smul := fun r x => by
    induction x using Quot.ind with | _ l =>
    change Quot.mk _ ((l.map _).map _) = Quot.mk _ ((l.map _).map _)
    rw [List.map_map, List.map_map]
    have hmap : l.map ((fun p => (f.toFun p.1, g.toFun p.2)) ∘ (fun p => (M1.smul r p.1, p.2))) =
        l.map ((fun p => (M2.smul r p.1, p.2)) ∘ (fun p => (f.toFun p.1, g.toFun p.2))) := by
      induction l with
      | nil => rfl
      | cons p t ih => simp only [List.map_cons, Function.comp, f.map_smul, ih]
    rw [hmap]

def rModHomId {R : CRing} (M : RMod R) : RModHom M M where
  toFun := id
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

def baseChange {R S : CRing} (f : RingHom R S) (M : RMod R) : RMod R :=
  tensorMod R M (ringAsMod f)

def baseChangeMap {R S T : CRing} (f : RingHom R S) (g : RingHom R T)
    (h : RingHom S T) (hcomm : ∀ r, h.toFun (f.toFun r) = g.toFun r) (M : RMod R) :
    RModHom (baseChange f M) (baseChange g M) :=
  tensorMap (rModHomId M)
    { toFun := h.toFun
      map_add := h.map_add
      map_smul := fun r (s : S.Carrier) => by
        change h.toFun (S.mul (f.toFun r) s) = T.mul (g.toFun r) (h.toFun s)
        rw [h.map_mul, hcomm] }

/-- An `R`-module `B` is flat over `R` if tensoring with `B` preserves injectivity of `R`-linear maps. -/
def IsFlatOver {R : CRing} (B : RMod R) : Prop :=
  ∀ (M1 M2 : RMod R) (f : RModHom M1 M2),
    (∀ x y, f.toFun x = f.toFun y → x = y) →
    ∀ u v, (tensorMap f (rModHomId B)).toFun u = (tensorMap f (rModHomId B)).toFun v → u = v

/-! ## 2. Power series $k[[t]]$, polynomials $k[t]$, and localization at $t$ -/

def finSum {α : Type} (add : α → α → α) (zero : α) : Nat → (Nat → α) → α
  | 0, _ => zero
  | n + 1, f => add (finSum add zero n f) (f n)

def powerSeriesRing (K : FieldK) : CRing where
  Carrier := Nat → K.Carrier
  zero := fun _ => K.zero
  one := fun n => if n = 0 then K.one else K.zero
  add := fun f g n => K.add (f n) (g n)
  neg := fun f n => K.neg (f n)
  mul := fun f g n => finSum K.add K.zero (n + 1) (fun i => K.mul (f i) (g (n - i)))
  add_assoc := fun f g h => funext (fun n => K.add_assoc (f n) (g n) (h n))
  zero_add := fun f => funext (fun n => K.zero_add (f n))
  add_comm := fun f g => funext (fun n => K.add_comm (f n) (g n))
  add_left_neg := fun f => funext (fun n => K.add_left_neg (f n))
  mul_assoc := fun f g h => funext (fun n => by
    have hsum_add : ∀ (m : Nat) (u v : Nat → K.Carrier),
        finSum K.add K.zero m (fun i => K.add (u i) (v i)) =
        K.add (finSum K.add K.zero m u) (finSum K.add K.zero m v) := by
      intro m u v
      induction m with
      | zero => exact (K.zero_add K.zero).symm
      | succ m ih =>
        simp only [finSum, ih]
        rw [K.add_assoc, K.add_assoc, ← K.add_assoc (finSum K.add K.zero m v) (u m),
            K.add_comm (finSum K.add K.zero m v) (u m), K.add_assoc, ← K.add_assoc]
    have hsum_ldist : ∀ (m : Nat) (c : K.Carrier) (u : Nat → K.Carrier),
        K.mul c (finSum K.add K.zero m u) = finSum K.add K.zero m (fun i => K.mul c (u i)) := by
      intro m c u
      induction m with
      | zero =>
        have h1 : K.add (K.mul c K.zero) (K.mul c K.zero) = K.mul c K.zero := by
          rw [← K.left_distrib, K.zero_add]
        have h2 := congrArg (K.add (K.neg (K.mul c K.zero))) h1
        rw [← K.add_assoc, K.add_left_neg, K.zero_add] at h2
        exact h2
      | succ m ih =>
        simp only [finSum, K.left_distrib, ih]
    have hsum_rdist : ∀ (m : Nat) (u : Nat → K.Carrier) (c : K.Carrier),
        K.mul (finSum K.add K.zero m u) c = finSum K.add K.zero m (fun i => K.mul (u i) c) := by
      intro m u c
      rw [K.mul_comm, hsum_ldist]
      have hcongr : ∀ (k : Nat) (a b : Nat → K.Carrier),
          (∀ i < k, a i = b i) → finSum K.add K.zero k a = finSum K.add K.zero k b := by
        intro k a b hab
        induction k with
        | zero => rfl
        | succ k ihk =>
          simp only [finSum]
          rw [ihk (fun i hi => hab i (Nat.lt_succ_of_lt hi)), hab k (Nat.lt_succ_self k)]
      exact hcongr m _ _ (fun i _ => K.mul_comm c (u i))
    have htri : ∀ (N : Nat) (F : Nat → Nat → K.Carrier),
        finSum K.add K.zero (N + 1) (fun j => finSum K.add K.zero (j + 1) (fun i => F i (j - i))) =
        finSum K.add K.zero (N + 1) (fun i => finSum K.add K.zero (N - i + 1) (fun r => F i r)) := by
      intro N F
      induction N with
      | zero => simp [finSum, K.zero_add]
      | succ N ih =>
        have hsplit : ∀ (m : Nat) (a : Nat → K.Carrier),
            finSum K.add K.zero (m + 1) a = K.add (finSum K.add K.zero m a) (a m) := fun _ _ => rfl
        rw [hsplit (N + 1), ih]
        have hrhs : finSum K.add K.zero (N + 2) (fun i => finSum K.add K.zero (N + 1 - i + 1) (fun r => F i r)) =
            K.add (finSum K.add K.zero (N + 1) (fun i => finSum K.add K.zero (N - i + 1) (fun r => F i r)))
                  (finSum K.add K.zero (N + 2) (fun i => F i (N + 1 - i))) := by
          have h1 : finSum K.add K.zero (N + 1) (fun i => finSum K.add K.zero (N + 1 - i + 1) (fun r => F i r)) =
              K.add (finSum K.add K.zero (N + 1) (fun i => finSum K.add K.zero (N - i + 1) (fun r => F i r)))
                    (finSum K.add K.zero (N + 1) (fun i => F i (N + 1 - i))) := by
            rw [← hsum_add]
            have hcongr : ∀ (k : Nat) (a b : Nat → K.Carrier),
                (∀ i < k, a i = b i) → finSum K.add K.zero k a = finSum K.add K.zero k b := by
              intro k a b hab
              induction k with
              | zero => rfl
              | succ k ihk =>
                simp only [finSum]
                rw [ihk (fun i hi => hab i (Nat.lt_succ_of_lt hi)), hab k (Nat.lt_succ_self k)]
            apply hcongr (N + 1)
            intro i hi
            have hsub : N + 1 - i = N - i + 1 := by omega
            rw [hsub]
            rfl
          rw [hsplit (N + 1), h1, hsplit (N + 1)]
          have hlast : finSum K.add K.zero (N + 1 - (N + 1) + 1) (fun r => F (N + 1) r) =
              F (N + 1) (N + 1 - (N + 1)) := by
            simp [finSum, K.zero_add]
          rw [hlast, K.add_assoc]
        exact hrhs.symm
    have hcongr : ∀ (k : Nat) (a b : Nat → K.Carrier),
        (∀ i < k, a i = b i) → finSum K.add K.zero k a = finSum K.add K.zero k b := by
      intro k a b hab
      induction k with
      | zero => rfl
      | succ k ihk =>
        simp only [finSum]
        rw [ihk (fun i hi => hab i (Nat.lt_succ_of_lt hi)), hab k (Nat.lt_succ_self k)]
    have hlhs : finSum K.add K.zero (n + 1)
          (fun j => K.mul (finSum K.add K.zero (j + 1) (fun i => K.mul (f i) (g (j - i)))) (h (n - j))) =
        finSum K.add K.zero (n + 1)
          (fun j => finSum K.add K.zero (j + 1) (fun i => K.mul (f i) (K.mul (g (j - i)) (h (n - j))))) := by
      apply hcongr (n + 1)
      intro j _
      rw [hsum_rdist]
      exact hcongr (j + 1) _ _ (fun i _ => K.mul_assoc (f i) (g (j - i)) (h (n - j)))
    have hrhs : finSum K.add K.zero (n + 1)
          (fun i => K.mul (f i) (finSum K.add K.zero (n - i + 1) (fun r => K.mul (g r) (h (n - i - r))))) =
        finSum K.add K.zero (n + 1)
          (fun i => finSum K.add K.zero (n - i + 1) (fun r => K.mul (f i) (K.mul (g r) (h (n - (i + r)))))) := by
      apply hcongr (n + 1)
      intro i _
      rw [hsum_ldist]
      apply hcongr (n - i + 1)
      intro r _
      have hsub : n - i - r = n - (i + r) := by omega
      rw [hsub]
    rw [hlhs, hrhs]
    have hmain := htri n (fun i r => K.mul (f i) (K.mul (g r) (h (n - (i + r)))))
    rw [← hmain]
    apply hcongr (n + 1)
    intro j _
    apply hcongr (j + 1)
    intro i hi
    have hij : i + (j - i) = j := by omega
    rw [hij])
  one_mul := fun f => funext (fun n => by
    have hmul0l : ∀ a : K.Carrier, K.mul K.zero a = K.zero := fun a => by
      have h1 : K.add (K.mul K.zero a) (K.mul K.zero a) = K.mul K.zero a := by
        rw [K.mul_comm, ← K.left_distrib, K.zero_add, K.mul_comm]
      have h2 := congrArg (K.add (K.neg (K.mul K.zero a))) h1
      rw [← K.add_assoc, K.add_left_neg, K.zero_add] at h2
      exact h2
    have hadd_r : ∀ a : K.Carrier, K.add a K.zero = a := fun a => by rw [K.add_comm, K.zero_add]
    have haux : ∀ m : Nat, m ≤ n →
        finSum K.add K.zero (m + 1) (fun i => K.mul (if i = 0 then K.one else K.zero) (f (n - i))) =
        f n := by
      intro m hm
      induction m with
      | zero => simp [finSum, K.zero_add, K.one_mul]
      | succ m ihm =>
        change K.add (finSum K.add K.zero (m + 1)
          (fun i => K.mul (if i = 0 then K.one else K.zero) (f (n - i))))
          (K.mul (if m + 1 = 0 then K.one else K.zero) (f (n - (m + 1)))) = f n
        rw [ihm (Nat.le_of_succ_le hm)]
        have hne : m + 1 ≠ 0 := Nat.succ_ne_zero m
        simp only [hne, ite_false, hmul0l, hadd_r]
    exact haux n (Nat.le_refl n))
  mul_comm := fun f g => funext (fun n => by
    have hrev : ∀ (m : Nat) (u : Nat → K.Carrier),
        finSum K.add K.zero m (fun i => u i) = finSum K.add K.zero m (fun i => u (m - 1 - i)) := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro u
        have hstep : ∀ (k : Nat) (v : Nat → K.Carrier),
            finSum K.add K.zero (k + 1) v = K.add (v 0) (finSum K.add K.zero k (fun i => v (i + 1))) := by
          intro k
          induction k with
          | zero => intro v; simp [finSum, K.zero_add, K.add_comm]
          | succ k ihk =>
            intro v
            change K.add (finSum K.add K.zero (k + 1) v) (v (k + 1)) =
              K.add (v 0) (K.add (finSum K.add K.zero k (fun i => v (i + 1))) (v (k + 1)))
            rw [ihk v, K.add_assoc]
        have hcongr : ∀ (k : Nat) (a b : Nat → K.Carrier),
            (∀ i < k, a i = b i) → finSum K.add K.zero k a = finSum K.add K.zero k b := by
          intro k a b hab
          induction k with
          | zero => rfl
          | succ k ihk =>
            simp only [finSum]
            rw [ihk (fun i hi => hab i (Nat.lt_succ_of_lt hi)), hab k (Nat.lt_succ_self k)]
        rw [hstep m (fun i => u (m + 1 - 1 - i))]
        simp only [Nat.add_sub_cancel, Nat.sub_zero]
        rw [K.add_comm]
        change K.add (finSum K.add K.zero m u) (u m) = _
        apply congrArg (fun x => K.add x (u m))
        rw [ih u]
        apply hcongr m
        intro i hi
        have heq : m - 1 - i = m - (i + 1) := by omega
        rw [heq]
    rw [hrev (n + 1) (fun i => K.mul (f i) (g (n - i)))]
    have hcongr : ∀ (k : Nat) (a b : Nat → K.Carrier),
        (∀ i < k, a i = b i) → finSum K.add K.zero k a = finSum K.add K.zero k b := by
      intro k a b hab
      induction k with
      | zero => rfl
      | succ k ihk =>
        simp only [finSum]
        rw [ihk (fun i hi => hab i (Nat.lt_succ_of_lt hi)), hab k (Nat.lt_succ_self k)]
    apply hcongr (n + 1)
    intro i hi
    have h1 : n + 1 - 1 - i = n - i := by omega
    have h2 : n - (n - i) = i := by omega
    rw [h1, h2, K.mul_comm])
  left_distrib := fun f g h => funext (fun n => by
    have hsum_add : ∀ (m : Nat) (u v : Nat → K.Carrier),
        finSum K.add K.zero m (fun i => K.add (u i) (v i)) =
        K.add (finSum K.add K.zero m u) (finSum K.add K.zero m v) := by
      intro m u v
      induction m with
      | zero => exact (K.zero_add K.zero).symm
      | succ m ih =>
        simp only [finSum, ih]
        rw [K.add_assoc, K.add_assoc, ← K.add_assoc (finSum K.add K.zero m v) (u m),
            K.add_comm (finSum K.add K.zero m v) (u m), K.add_assoc, ← K.add_assoc]
    have hcongr : ∀ (k : Nat) (a b : Nat → K.Carrier),
        (∀ i < k, a i = b i) → finSum K.add K.zero k a = finSum K.add K.zero k b := by
      intro k a b hab
      induction k with
      | zero => rfl
      | succ k ihk =>
        simp only [finSum]
        rw [ihk (fun i hi => hab i (Nat.lt_succ_of_lt hi)), hab k (Nat.lt_succ_self k)]
    rw [← hsum_add]
    exact hcongr (n + 1) _ _ (fun i _ => K.left_distrib (f i) (g (n - i)) (h (n - i))))

def Poly (K : FieldK) : Type :=
  { f : Nat → K.Carrier // ∃ N : Nat, ∀ n, N ≤ n → f n = K.zero }

def polyRing (K : FieldK) : CRing where
  Carrier := Poly K
  zero := ⟨(powerSeriesRing K).zero, ⟨0, fun _ _ => rfl⟩⟩
  one := ⟨(powerSeriesRing K).one, ⟨1, fun n hn => by
    have hne : n ≠ 0 := by omega
    simp [powerSeriesRing, hne]⟩⟩
  add := fun p q => ⟨(powerSeriesRing K).add p.1 q.1, by
    rcases p.2 with ⟨Np, hp⟩
    rcases q.2 with ⟨Nq, hq⟩
    refine ⟨max Np Nq, fun n hn => ?_⟩
    have h1 : Np ≤ n := by omega
    have h2 : Nq ≤ n := by omega
    change K.add (p.1 n) (q.1 n) = K.zero
    rw [hp n h1, hq n h2, K.zero_add]⟩
  neg := fun p => ⟨(powerSeriesRing K).neg p.1, by
    rcases p.2 with ⟨Np, hp⟩
    refine ⟨Np, fun n hn => ?_⟩
    change K.neg (p.1 n) = K.zero
    rw [hp n hn]
    have h1 := K.add_left_neg K.zero
    rw [K.add_comm, K.zero_add] at h1
    exact h1⟩
  mul := fun p q => ⟨(powerSeriesRing K).mul p.1 q.1, by
    rcases p.2 with ⟨Np, hp⟩
    rcases q.2 with ⟨Nq, hq⟩
    refine ⟨Np + Nq, fun n hn => ?_⟩
    have hmul0r : ∀ a : K.Carrier, K.mul a K.zero = K.zero := fun a => by
      have h1 : K.add (K.mul a K.zero) (K.mul a K.zero) = K.mul a K.zero := by
        rw [← K.left_distrib, K.zero_add]
      have h2 := congrArg (K.add (K.neg (K.mul a K.zero))) h1
      rw [← K.add_assoc, K.add_left_neg, K.zero_add] at h2
      exact h2
    have hmul0l : ∀ a : K.Carrier, K.mul K.zero a = K.zero := fun a => by
      rw [K.mul_comm]; exact hmul0r a
    have hsum0 : ∀ (m : Nat) (u : Nat → K.Carrier),
        (∀ i < m, u i = K.zero) → finSum K.add K.zero m u = K.zero := by
      intro m u hu
      induction m with
      | zero => rfl
      | succ m ih =>
        simp only [finSum]
        rw [ih (fun i hi => hu i (Nat.lt_succ_of_lt hi)), hu m (Nat.lt_succ_self m), K.zero_add]
    apply hsum0
    intro i _
    by_cases hi : Np ≤ i
    · rw [hp i hi, hmul0l]
    · have hni : Nq ≤ n - i := by omega
      rw [hq (n - i) hni, hmul0r]⟩
  add_assoc := fun a b c => Subtype.ext ((powerSeriesRing K).add_assoc a.1 b.1 c.1)
  zero_add := fun a => Subtype.ext ((powerSeriesRing K).zero_add a.1)
  add_comm := fun a b => Subtype.ext ((powerSeriesRing K).add_comm a.1 b.1)
  add_left_neg := fun a => Subtype.ext ((powerSeriesRing K).add_left_neg a.1)
  mul_assoc := fun a b c => Subtype.ext ((powerSeriesRing K).mul_assoc a.1 b.1 c.1)
  one_mul := fun a => Subtype.ext ((powerSeriesRing K).one_mul a.1)
  mul_comm := fun a b => Subtype.ext ((powerSeriesRing K).mul_comm a.1 b.1)
  left_distrib := fun a b c => Subtype.ext ((powerSeriesRing K).left_distrib a.1 b.1 c.1)

def polyToPowerSeries (K : FieldK) : RingHom (polyRing K) (powerSeriesRing K) where
  toFun := fun p => p.1
  map_zero := rfl
  map_one := rfl
  map_add := fun _ _ => rfl
  map_mul := fun _ _ => rfl

def psT (K : FieldK) : (powerSeriesRing K).Carrier :=
  fun n => if n = 1 then K.one else K.zero

def polyT (K : FieldK) : (polyRing K).Carrier :=
  ⟨psT K, ⟨2, fun n hn => by
    have hne : n ≠ 1 := by omega
    simp [psT, hne]⟩⟩

/-! ## 3. Generic localization $R[t^{-1}]$ at a ring element $t$ -/

def powR (R : CRing) (t : R.Carrier) : Nat → R.Carrier
  | 0 => R.one
  | n + 1 => R.mul t (powR R t n)

def LocRel (R : CRing) (t : R.Carrier) (a b : R.Carrier × Nat) : Prop :=
  R.mul (powR R t b.2) a.1 = R.mul (powR R t a.2) b.1

abbrev LocCarrier (R : CRing) (t : R.Carrier) : Type :=
  Quot (LocRel R t)

def locMk (R : CRing) (t : R.Carrier) (a : R.Carrier) (n : Nat) : LocCarrier R t :=
  Quot.mk (LocRel R t) (a, n)

def locRing (R : CRing) (t : R.Carrier) : CRing where
  Carrier := LocCarrier R t
  zero := locMk R t R.zero 0
  one := locMk R t R.one 0
  add := quotLift₂
    (fun a b => locMk R t (R.add (R.mul (powR R t b.2) a.1) (R.mul (powR R t a.2) b.1)) (a.2 + b.2))
    (fun a b1 b2 hb => Quot.sound (by
      have hpow_add : ∀ m n, powR R t (m + n) = R.mul (powR R t m) (powR R t n) := by
        intro m n
        induction m with
        | zero => simp [powR, R.one_mul]
        | succ m ih =>
          rw [Nat.succ_add]
          simp only [powR, ih, R.mul_assoc]
      change R.mul (powR R t (a.2 + b2.2)) (R.add (R.mul (powR R t b1.2) a.1) (R.mul (powR R t a.2) b1.1)) =
        R.mul (powR R t (a.2 + b1.2)) (R.add (R.mul (powR R t b2.2) a.1) (R.mul (powR R t a.2) b2.1))
      rw [R.left_distrib, R.left_distrib, hpow_add, hpow_add]
      have h1 : R.mul (R.mul (powR R t a.2) (powR R t b2.2)) (R.mul (powR R t b1.2) a.1) =
          R.mul (R.mul (powR R t a.2) (powR R t b1.2)) (R.mul (powR R t b2.2) a.1) := by
        rw [R.mul_assoc, R.mul_assoc, ← R.mul_assoc (powR R t b2.2), R.mul_comm (powR R t b2.2) (powR R t b1.2), R.mul_assoc]
      have h2 : R.mul (R.mul (powR R t a.2) (powR R t b2.2)) (R.mul (powR R t a.2) b1.1) =
          R.mul (R.mul (powR R t a.2) (powR R t b1.2)) (R.mul (powR R t a.2) b2.1) := by
        calc R.mul (R.mul (powR R t a.2) (powR R t b2.2)) (R.mul (powR R t a.2) b1.1)
            = R.mul (R.mul (powR R t a.2) (powR R t a.2)) (R.mul (powR R t b2.2) b1.1) := by
              rw [R.mul_assoc, R.mul_assoc, ← R.mul_assoc (powR R t b2.2), R.mul_comm (powR R t b2.2) (powR R t a.2),
                  R.mul_assoc, ← R.mul_assoc]
          _ = R.mul (R.mul (powR R t a.2) (powR R t a.2)) (R.mul (powR R t b1.2) b2.1) := by rw [hb]
          _ = R.mul (R.mul (powR R t a.2) (powR R t b1.2)) (R.mul (powR R t a.2) b2.1) := by
              rw [R.mul_assoc, R.mul_assoc, ← R.mul_assoc (powR R t a.2) (powR R t b1.2),
                  R.mul_comm (powR R t a.2) (powR R t b1.2), R.mul_assoc, ← R.mul_assoc]
      rw [h1, h2]))
    (fun a1 a2 b ha => Quot.sound (by
      have hpow_add : ∀ m n, powR R t (m + n) = R.mul (powR R t m) (powR R t n) := by
        intro m n
        induction m with
        | zero => simp [powR, R.one_mul]
        | succ m ih =>
          rw [Nat.succ_add]
          simp only [powR, ih, R.mul_assoc]
      change R.mul (powR R t (a2.2 + b.2)) (R.add (R.mul (powR R t b.2) a1.1) (R.mul (powR R t a1.2) b.1)) =
        R.mul (powR R t (a1.2 + b.2)) (R.add (R.mul (powR R t b.2) a2.1) (R.mul (powR R t a2.2) b.1))
      rw [R.left_distrib, R.left_distrib, hpow_add, hpow_add]
      have h1 : R.mul (R.mul (powR R t a2.2) (powR R t b.2)) (R.mul (powR R t b.2) a1.1) =
          R.mul (R.mul (powR R t a1.2) (powR R t b.2)) (R.mul (powR R t b.2) a2.1) := by
        calc R.mul (R.mul (powR R t a2.2) (powR R t b.2)) (R.mul (powR R t b.2) a1.1)
            = R.mul (R.mul (powR R t b.2) (powR R t b.2)) (R.mul (powR R t a2.2) a1.1) := by
              rw [R.mul_comm (powR R t a2.2) (powR R t b.2), R.mul_assoc, R.mul_assoc,
                  ← R.mul_assoc (powR R t a2.2), R.mul_comm (powR R t a2.2) (powR R t b.2),
                  R.mul_assoc, ← R.mul_assoc]
          _ = R.mul (R.mul (powR R t b.2) (powR R t b.2)) (R.mul (powR R t a1.2) a2.1) := by rw [ha]
          _ = R.mul (R.mul (powR R t a1.2) (powR R t b.2)) (R.mul (powR R t b.2) a2.1) := by
              rw [R.mul_assoc, R.mul_assoc, ← R.mul_assoc (powR R t b.2) (powR R t a1.2),
                  R.mul_comm (powR R t b.2) (powR R t a1.2), R.mul_assoc, ← R.mul_assoc,
                  R.mul_comm (powR R t b.2) (powR R t a1.2), R.mul_assoc]
      have h2 : R.mul (R.mul (powR R t a2.2) (powR R t b.2)) (R.mul (powR R t a1.2) b.1) =
          R.mul (R.mul (powR R t a1.2) (powR R t b.2)) (R.mul (powR R t a2.2) b.1) := by
        calc R.mul (R.mul (powR R t a2.2) (powR R t b.2)) (R.mul (powR R t a1.2) b.1)
            = R.mul (R.mul (powR R t a2.2) (powR R t a1.2)) (R.mul (powR R t b.2) b.1) := by
              rw [R.mul_assoc, R.mul_assoc, ← R.mul_assoc (powR R t b.2),
                  R.mul_comm (powR R t b.2) (powR R t a1.2), R.mul_assoc, ← R.mul_assoc]
          _ = R.mul (R.mul (powR R t a1.2) (powR R t a2.2)) (R.mul (powR R t b.2) b.1) := by
              rw [R.mul_comm (powR R t a2.2) (powR R t a1.2)]
          _ = R.mul (R.mul (powR R t a1.2) (powR R t b.2)) (R.mul (powR R t a2.2) b.1) := by
              rw [R.mul_assoc, R.mul_assoc, ← R.mul_assoc (powR R t a2.2) (powR R t b.2),
                  R.mul_comm (powR R t a2.2) (powR R t b.2), R.mul_assoc, ← R.mul_assoc]
      rw [h1, h2]))
  neg := Quot.lift
    (fun a => locMk R t (R.neg a.1) a.2)
    (fun a b hab => Quot.sound (by
      have hneg_mul : ∀ r x, R.mul r (R.neg x) = R.neg (R.mul r x) := by
        intro r x
        have h0 : R.mul r R.zero = R.zero := by
          have h1 : R.add (R.mul r R.zero) (R.mul r R.zero) = R.mul r R.zero := by
            rw [← R.left_distrib, R.zero_add]
          have h2 := congrArg (R.add (R.neg (R.mul r R.zero))) h1
          rw [← R.add_assoc, R.add_left_neg, R.zero_add] at h2
          exact h2
        have h1 : R.add (R.mul r (R.neg x)) (R.mul r x) = R.zero := by
          rw [← R.left_distrib, R.add_left_neg, h0]
        have h2 := congrArg (fun u => R.add u (R.neg (R.mul r x))) h1
        rw [R.add_assoc, R.add_comm (R.mul r x), R.add_left_neg, R.add_comm _ R.zero, R.zero_add, R.zero_add] at h2
        exact h2
      change R.mul (powR R t b.2) (R.neg a.1) = R.mul (powR R t a.2) (R.neg b.1)
      rw [hneg_mul, hneg_mul, hab]))
  mul := quotLift₂
    (fun a b => locMk R t (R.mul a.1 b.1) (a.2 + b.2))
    (fun a b1 b2 hb => Quot.sound (by
      have hpow_add : ∀ m n, powR R t (m + n) = R.mul (powR R t m) (powR R t n) := by
        intro m n
        induction m with
        | zero => simp [powR, R.one_mul]
        | succ m ih => rw [Nat.succ_add]; simp only [powR, ih, R.mul_assoc]
      change R.mul (powR R t (a.2 + b2.2)) (R.mul a.1 b1.1) =
        R.mul (powR R t (a.2 + b1.2)) (R.mul a.1 b2.1)
      rw [hpow_add, hpow_add]
      calc R.mul (R.mul (powR R t a.2) (powR R t b2.2)) (R.mul a.1 b1.1)
          = R.mul (R.mul (powR R t a.2) a.1) (R.mul (powR R t b2.2) b1.1) := by
            rw [R.mul_assoc, R.mul_assoc, ← R.mul_assoc (powR R t b2.2), R.mul_comm (powR R t b2.2) a.1,
                R.mul_assoc, ← R.mul_assoc]
        _ = R.mul (R.mul (powR R t a.2) a.1) (R.mul (powR R t b1.2) b2.1) := by rw [hb]
        _ = R.mul (R.mul (powR R t a.2) (powR R t b1.2)) (R.mul a.1 b2.1) := by
            rw [R.mul_assoc, R.mul_assoc, ← R.mul_assoc a.1 (powR R t b1.2),
                R.mul_comm a.1 (powR R t b1.2), R.mul_assoc, ← R.mul_assoc]))
    (fun a1 a2 b ha => Quot.sound (by
      have hpow_add : ∀ m n, powR R t (m + n) = R.mul (powR R t m) (powR R t n) := by
        intro m n
        induction m with
        | zero => simp [powR, R.one_mul]
        | succ m ih => rw [Nat.succ_add]; simp only [powR, ih, R.mul_assoc]
      change R.mul (powR R t (a2.2 + b.2)) (R.mul a1.1 b.1) =
        R.mul (powR R t (a1.2 + b.2)) (R.mul a2.1 b.1)
      rw [hpow_add, hpow_add]
      calc R.mul (R.mul (powR R t a2.2) (powR R t b.2)) (R.mul a1.1 b.1)
          = R.mul (R.mul (powR R t b.2) b.1) (R.mul (powR R t a2.2) a1.1) := by
            rw [R.mul_comm (powR R t a2.2) (powR R t b.2), R.mul_assoc, R.mul_assoc,
                ← R.mul_assoc (powR R t a2.2), R.mul_comm (R.mul (powR R t a2.2) a1.1) b.1,
                ← R.mul_assoc]
        _ = R.mul (R.mul (powR R t b.2) b.1) (R.mul (powR R t a1.2) a2.1) := by rw [ha]
        _ = R.mul (R.mul (powR R t a1.2) (powR R t b.2)) (R.mul a2.1 b.1) := by
            rw [R.mul_assoc, R.mul_comm b.1 (R.mul (powR R t a1.2) a2.1),
                R.mul_assoc (powR R t a1.2), ← R.mul_assoc,
                R.mul_comm (powR R t b.2) (powR R t a1.2), R.mul_assoc]))
  add_assoc := fun x y z => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    induction z using Quot.ind with | _ c =>
    apply Quot.sound
    have hpow_add : ∀ m n, powR R t (m + n) = R.mul (powR R t m) (powR R t n) := by
      intro m n
      induction m with
      | zero => simp [powR, R.one_mul]
      | succ m ih => rw [Nat.succ_add]; simp only [powR, ih, R.mul_assoc]
    change R.mul (powR R t (a.2 + (b.2 + c.2)))
      (R.add (R.mul (powR R t c.2) (R.add (R.mul (powR R t b.2) a.1) (R.mul (powR R t a.2) b.1)))
             (R.mul (powR R t (a.2 + b.2)) c.1)) =
      R.mul (powR R t ((a.2 + b.2) + c.2))
      (R.add (R.mul (powR R t (b.2 + c.2)) a.1)
             (R.mul (powR R t a.2) (R.add (R.mul (powR R t c.2) b.1) (R.mul (powR R t b.2) c.1))))
    rw [Nat.add_assoc a.2 b.2 c.2]
    apply congrArg (R.mul (powR R t (a.2 + (b.2 + c.2))))
    rw [R.left_distrib, R.left_distrib, hpow_add, hpow_add, R.add_assoc]
    have h1 : R.mul (powR R t c.2) (R.mul (powR R t b.2) a.1) =
        R.mul (R.mul (powR R t b.2) (powR R t c.2)) a.1 := by
      rw [← R.mul_assoc, R.mul_comm (powR R t c.2) (powR R t b.2)]
    have h2 : R.mul (powR R t c.2) (R.mul (powR R t a.2) b.1) =
        R.mul (powR R t a.2) (R.mul (powR R t c.2) b.1) := by
      rw [← R.mul_assoc, R.mul_comm (powR R t c.2) (powR R t a.2), R.mul_assoc]
    have h3 : R.mul (R.mul (powR R t a.2) (powR R t b.2)) c.1 =
        R.mul (powR R t a.2) (R.mul (powR R t b.2) c.1) := R.mul_assoc _ _ _
    rw [h1, h2, h3]
  zero_add := fun x => by
    induction x using Quot.ind with | _ a =>
    apply Quot.sound
    have h0 : R.mul (powR R t a.2) R.zero = R.zero := by
      have h1 : R.add (R.mul (powR R t a.2) R.zero) (R.mul (powR R t a.2) R.zero) =
          R.mul (powR R t a.2) R.zero := by rw [← R.left_distrib, R.zero_add]
      have h2 := congrArg (R.add (R.neg (R.mul (powR R t a.2) R.zero))) h1
      rw [← R.add_assoc, R.add_left_neg, R.zero_add] at h2
      exact h2
    change R.mul (powR R t a.2) (R.add (R.mul (powR R t a.2) R.zero) (R.mul (powR R t 0) a.1)) =
      R.mul (powR R t (0 + a.2)) a.1
    rw [h0, R.zero_add, Nat.zero_add]
    simp only [powR, R.one_mul]
  add_comm := fun x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    apply Quot.sound
    change R.mul (powR R t (b.2 + a.2)) (R.add (R.mul (powR R t b.2) a.1) (R.mul (powR R t a.2) b.1)) =
      R.mul (powR R t (a.2 + b.2)) (R.add (R.mul (powR R t a.2) b.1) (R.mul (powR R t b.2) a.1))
    rw [Nat.add_comm b.2 a.2, R.add_comm (R.mul (powR R t b.2) a.1)]
  add_left_neg := fun x => by
    induction x using Quot.ind with | _ a =>
    apply Quot.sound
    have h0 : ∀ r, R.mul r R.zero = R.zero := fun r => by
      have h1 : R.add (R.mul r R.zero) (R.mul r R.zero) = R.mul r R.zero := by
        rw [← R.left_distrib, R.zero_add]
      have h2 := congrArg (R.add (R.neg (R.mul r R.zero))) h1
      rw [← R.add_assoc, R.add_left_neg, R.zero_add] at h2
      exact h2
    change R.mul (powR R t 0) (R.add (R.mul (powR R t a.2) (R.neg a.1)) (R.mul (powR R t a.2) a.1)) =
      R.mul (powR R t (a.2 + a.2)) R.zero
    rw [← R.left_distrib, R.add_left_neg, h0, h0, h0]
  mul_assoc := fun x y z => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    induction z using Quot.ind with | _ c =>
    apply Quot.sound
    change R.mul (powR R t (a.2 + (b.2 + c.2))) (R.mul (R.mul a.1 b.1) c.1) =
      R.mul (powR R t ((a.2 + b.2) + c.2)) (R.mul a.1 (R.mul b.1 c.1))
    rw [Nat.add_assoc, R.mul_assoc]
  one_mul := fun x => by
    induction x using Quot.ind with | _ a =>
    apply Quot.sound
    change R.mul (powR R t a.2) (R.mul R.one a.1) = R.mul (powR R t (0 + a.2)) a.1
    rw [R.one_mul, Nat.zero_add]
  mul_comm := fun x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    apply Quot.sound
    change R.mul (powR R t (b.2 + a.2)) (R.mul a.1 b.1) =
      R.mul (powR R t (a.2 + b.2)) (R.mul b.1 a.1)
    rw [Nat.add_comm, R.mul_comm a.1 b.1]
  left_distrib := fun x y z => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    induction z using Quot.ind with | _ c =>
    apply Quot.sound
    have hpow_add : ∀ m n, powR R t (m + n) = R.mul (powR R t m) (powR R t n) := by
      intro m n
      induction m with
      | zero => simp [powR, R.one_mul]
      | succ m ih => rw [Nat.succ_add]; simp only [powR, ih, R.mul_assoc]
    change R.mul (powR R t ((a.2 + b.2) + (a.2 + c.2)))
      (R.mul a.1 (R.add (R.mul (powR R t c.2) b.1) (R.mul (powR R t b.2) c.1))) =
      R.mul (powR R t (a.2 + (b.2 + c.2)))
      (R.add (R.mul (powR R t (a.2 + c.2)) (R.mul a.1 b.1))
             (R.mul (powR R t (a.2 + b.2)) (R.mul a.1 c.1)))
    have hidx : (a.2 + b.2) + (a.2 + c.2) = a.2 + (a.2 + (b.2 + c.2)) := by omega
    rw [hidx, hpow_add a.2 (a.2 + (b.2 + c.2)),
        R.mul_comm (powR R t a.2) (powR R t (a.2 + (b.2 + c.2))), R.mul_assoc]
    apply congrArg (R.mul (powR R t (a.2 + (b.2 + c.2))))
    rw [R.left_distrib, R.left_distrib, hpow_add, hpow_add]
    have h1 : R.mul (powR R t a.2) (R.mul a.1 (R.mul (powR R t c.2) b.1)) =
        R.mul (R.mul (powR R t a.2) (powR R t c.2)) (R.mul a.1 b.1) := by
      rw [← R.mul_assoc a.1, R.mul_comm a.1 (powR R t c.2), R.mul_assoc (powR R t c.2),
          ← R.mul_assoc (powR R t a.2)]
    have h2 : R.mul (powR R t a.2) (R.mul a.1 (R.mul (powR R t b.2) c.1)) =
        R.mul (R.mul (powR R t a.2) (powR R t b.2)) (R.mul a.1 c.1) := by
      rw [← R.mul_assoc a.1, R.mul_comm a.1 (powR R t b.2), R.mul_assoc (powR R t b.2),
          ← R.mul_assoc (powR R t a.2)]
    rw [h1, h2]

def toLoc (R : CRing) (t : R.Carrier) : RingHom R (locRing R t) where
  toFun := fun r => locMk R t r 0
  map_zero := rfl
  map_one := rfl
  map_add := fun a b => Quot.sound (by
    change R.mul (powR R t (0 + 0)) (R.add a b) =
      R.mul (powR R t 0) (R.add (R.mul (powR R t 0) a) (R.mul (powR R t 0) b))
    simp only [powR, R.one_mul])
  map_mul := fun a b => Quot.sound (by
    change R.mul (powR R t (0 + 0)) (R.mul a b) = R.mul (powR R t 0) (R.mul a b)
    rfl)

def locMap {R S : CRing} (f : RingHom R S) (tR : R.Carrier) (tS : S.Carrier)
    (hft : f.toFun tR = tS) :
    RingHom (locRing R tR) (locRing S tS) where
  toFun := Quot.lift
    (fun a => locMk S tS (f.toFun a.1) a.2)
    (fun a b hab => Quot.sound (by
      have hpow : ∀ n, f.toFun (powR R tR n) = powR S tS n := by
        intro n
        induction n with
        | zero => exact f.map_one
        | succ n ih => simp only [powR, f.map_mul, hft, ih]
      change S.mul (powR S tS b.2) (f.toFun a.1) = S.mul (powR S tS a.2) (f.toFun b.1)
      rw [← hpow b.2, ← hpow a.2, ← f.map_mul, ← f.map_mul, hab]))
  map_zero := Quot.sound (by
    change S.mul (powR S tS 0) (f.toFun R.zero) = S.mul (powR S tS 0) S.zero
    rw [f.map_zero])
  map_one := Quot.sound (by
    change S.mul (powR S tS 0) (f.toFun R.one) = S.mul (powR S tS 0) S.one
    rw [f.map_one])
  map_add := fun x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    apply Quot.sound
    have hpow : ∀ n, f.toFun (powR R tR n) = powR S tS n := by
      intro n
      induction n with
      | zero => exact f.map_one
      | succ n ih => simp only [powR, f.map_mul, hft, ih]
    change S.mul (powR S tS (a.2 + b.2))
      (f.toFun (R.add (R.mul (powR R tR b.2) a.1) (R.mul (powR R tR a.2) b.1))) =
      S.mul (powR S tS (a.2 + b.2))
      (S.add (S.mul (powR S tS b.2) (f.toFun a.1)) (S.mul (powR S tS a.2) (f.toFun b.1)))
    rw [f.map_add, f.map_mul, f.map_mul, hpow, hpow]
  map_mul := fun x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    apply Quot.sound
    change S.mul (powR S tS (a.2 + b.2)) (f.toFun (R.mul a.1 b.1)) =
      S.mul (powR S tS (a.2 + b.2)) (S.mul (f.toFun a.1) (f.toFun b.1))
    rw [f.map_mul]

def laurentPolyRing (K : FieldK) : CRing :=
  locRing (polyRing K) (polyT K)

def laurentSeriesRing (K : FieldK) : CRing :=
  locRing (powerSeriesRing K) (psT K)

def polyToLaurentPoly (K : FieldK) : RingHom (polyRing K) (laurentPolyRing K) :=
  toLoc (polyRing K) (polyT K)

def powerSeriesToLaurentSeries (K : FieldK) :
    RingHom (powerSeriesRing K) (laurentSeriesRing K) :=
  toLoc (powerSeriesRing K) (psT K)

def laurentPolyToLaurentSeries (K : FieldK) :
    RingHom (laurentPolyRing K) (laurentSeriesRing K) :=
  locMap (polyToPowerSeries K) (polyT K) (psT K) rfl

def polyToLaurentSeries (K : FieldK) : RingHom (polyRing K) (laurentSeriesRing K) where
  toFun := fun p => (powerSeriesToLaurentSeries K).toFun ((polyToPowerSeries K).toFun p)
  map_zero := by rw [(polyToPowerSeries K).map_zero, (powerSeriesToLaurentSeries K).map_zero]
  map_one := by rw [(polyToPowerSeries K).map_one, (powerSeriesToLaurentSeries K).map_one]
  map_add := fun a b => by rw [(polyToPowerSeries K).map_add, (powerSeriesToLaurentSeries K).map_add]
  map_mul := fun a b => by rw [(polyToPowerSeries K).map_mul, (powerSeriesToLaurentSeries K).map_mul]

/-! ## 4. Quasi-coherent sheaves on $\mathbb{P}^1_k$, Čech & formal complexes, and main statement -/

/-- A quasi-coherent sheaf $\mathcal{F}$ on $\mathbb{P}^1_k = \operatorname{Spec} k[x] \cup \operatorname{Spec} k[t]$
    ($t = x^{-1}$) specified by its modules of sections on the south chart $\operatorname{Spec} k[x]$
    and north chart $\operatorname{Spec} k[t]$, together with the restriction/gluing map
    $\mathcal{F}(\operatorname{Spec} k[x]) \to \mathcal{F}(\operatorname{Spec} k[t, t^{-1}])$. -/
structure QCohP1 (K : FieldK) where
  M_south : RMod (polyRing K)
  M_north : RMod (polyRing K)
  southToOverlap : M_south.Carrier → (baseChange (polyToLaurentPoly K) M_north).Carrier
  southToOverlap_zero : southToOverlap M_south.zero = (baseChange (polyToLaurentPoly K) M_north).zero
  southToOverlap_add : ∀ x y,
    southToOverlap (M_south.add x y) =
      (baseChange (polyToLaurentPoly K) M_north).add (southToOverlap x) (southToOverlap y)

def jFor (K : FieldK) (M : RMod (polyRing K)) :
    RModHom (baseChange (polyToPowerSeries K) M) (baseChange (polyToLaurentSeries K) M) :=
  baseChangeMap (polyToPowerSeries K) (polyToLaurentSeries K)
    (powerSeriesToLaurentSeries K) (fun _ => rfl) M

def jLoc (K : FieldK) (M : RMod (polyRing K)) :
    RModHom (baseChange (polyToLaurentPoly K) M) (baseChange (polyToLaurentSeries K) M) :=
  baseChangeMap (polyToLaurentPoly K) (polyToLaurentSeries K)
    (laurentPolyToLaurentSeries K) (fun _ => rfl) M

def iotaFor (K : FieldK) (M : RMod (polyRing K)) (m : M.Carrier) :
    (baseChange (polyToPowerSeries K) M).Carrier :=
  tmk m (powerSeriesRing K).one

def iotaLoc (K : FieldK) (M : RMod (polyRing K)) (m : M.Carrier) :
    (baseChange (polyToLaurentPoly K) M).Carrier :=
  tmk m (laurentPolyRing K).one

/-- Differential of the Zariski Čech complex
    $C(\mathcal{F}) = [\mathcal{F}(k[x]) \oplus \mathcal{F}(k[t]) \to \mathcal{F}(k[t, t^{-1}])]$. -/
def dZar {K : FieldK} (F : QCohP1 K)
    (x : F.M_south.Carrier × F.M_north.Carrier) :
    (baseChange (polyToLaurentPoly K) F.M_north).Carrier :=
  (baseChange (polyToLaurentPoly K) F.M_north).add
    (F.southToOverlap x.1)
    ((baseChange (polyToLaurentPoly K) F.M_north).neg (iotaLoc K F.M_north x.2))

/-- Differential of the formal-completion complex
    $C_{\mathrm{for}}(\mathcal{F}) = [\mathcal{F}(k[x]) \oplus \mathcal{F}(k[[t]]) \to \mathcal{F}(k((t)))]$. -/
def dFor {K : FieldK} (F : QCohP1 K)
    (y : F.M_south.Carrier × (baseChange (polyToPowerSeries K) F.M_north).Carrier) :
    (baseChange (polyToLaurentSeries K) F.M_north).Carrier :=
  (baseChange (polyToLaurentSeries K) F.M_north).add
    ((jLoc K F.M_north).toFun (F.southToOverlap y.1))
    ((baseChange (polyToLaurentSeries K) F.M_north).neg ((jFor K F.M_north).toFun y.2))

/-- Degree-0 component of the comparison morphism $C(\mathcal{F}) \to C_{\mathrm{for}}(\mathcal{F})$. -/
def comp0 {K : FieldK} (F : QCohP1 K)
    (x : F.M_south.Carrier × F.M_north.Carrier) :
    F.M_south.Carrier × (baseChange (polyToPowerSeries K) F.M_north).Carrier :=
  (x.1, iotaFor K F.M_north x.2)

/-- Degree-1 component of the comparison morphism $C(\mathcal{F}) \to C_{\mathrm{for}}(\mathcal{F})$. -/
def comp1 {K : FieldK} (F : QCohP1 K)
    (v : (baseChange (polyToLaurentPoly K) F.M_north).Carrier) :
    (baseChange (polyToLaurentSeries K) F.M_north).Carrier :=
  (jLoc K F.M_north).toFun v

/-- Canonical multiplication map $k[[t]] \otimes_{k[t]} k[t, t^{-1}] \to k((t))$
    representing the fiber product $\operatorname{Spec} k[[t]] \times_{\mathbb{P}^1_k} \operatorname{Spec} k[x]$. -/
def fiberProdMul (K : FieldK) :
    TensorProd (polyRing K)
      (ringAsMod (polyToPowerSeries K))
      (ringAsMod (polyToLaurentPoly K)) →
    (laurentSeriesRing K).Carrier :=
  Quot.lift
    (fun l => l.foldl
      (fun acc p => (laurentSeriesRing K).add acc
        ((laurentSeriesRing K).mul
          ((powerSeriesToLaurentSeries K).toFun p.1)
          ((laurentPolyToLaurentSeries K).toFun p.2)))
      (laurentSeriesRing K).zero)
    (fun l1 l2 h => by
      let step : (laurentSeriesRing K).Carrier →
          ((ringAsMod (polyToPowerSeries K)).Carrier × (ringAsMod (polyToLaurentPoly K)).Carrier) →
          (laurentSeriesRing K).Carrier :=
        fun acc p => (laurentSeriesRing K).add acc
          ((laurentSeriesRing K).mul
            ((powerSeriesToLaurentSeries K).toFun p.1)
            ((laurentPolyToLaurentSeries K).toFun p.2))
      have hfold_shift : ∀ (a : List ((ringAsMod (polyToPowerSeries K)).Carrier ×
            (ringAsMod (polyToLaurentPoly K)).Carrier))
          (init : (laurentSeriesRing K).Carrier),
          List.foldl step init a =
          (laurentSeriesRing K).add init (List.foldl step (laurentSeriesRing K).zero a) := by
        intro a
        induction a with
        | nil =>
          intro init
          simp only [List.foldl_nil]
          rw [(laurentSeriesRing K).add_comm, (laurentSeriesRing K).zero_add]
        | cons p t ih =>
          intro init
          simp only [List.foldl_cons]
          rw [ih, ih (step (laurentSeriesRing K).zero p)]
          dsimp only [step]
          rw [(laurentSeriesRing K).zero_add, (laurentSeriesRing K).add_assoc]
      have hmul0r : ∀ a : (laurentSeriesRing K).Carrier,
          (laurentSeriesRing K).mul a (laurentSeriesRing K).zero = (laurentSeriesRing K).zero := fun a => by
        have h1 : (laurentSeriesRing K).add ((laurentSeriesRing K).mul a (laurentSeriesRing K).zero)
            ((laurentSeriesRing K).mul a (laurentSeriesRing K).zero) =
            (laurentSeriesRing K).mul a (laurentSeriesRing K).zero := by
          rw [← (laurentSeriesRing K).left_distrib, (laurentSeriesRing K).zero_add]
        have h2 := congrArg ((laurentSeriesRing K).add ((laurentSeriesRing K).neg ((laurentSeriesRing K).mul a (laurentSeriesRing K).zero))) h1
        rw [← (laurentSeriesRing K).add_assoc, (laurentSeriesRing K).add_left_neg, (laurentSeriesRing K).zero_add] at h2
        exact h2
      have hmul0l : ∀ a : (laurentSeriesRing K).Carrier,
          (laurentSeriesRing K).mul (laurentSeriesRing K).zero a = (laurentSeriesRing K).zero := fun a => by
        rw [(laurentSeriesRing K).mul_comm]; exact hmul0r a
      change List.foldl step (laurentSeriesRing K).zero l1 = List.foldl step (laurentSeriesRing K).zero l2
      induction h with
      | refl _ => rfl
      | symm _ ih => exact ih.symm
      | trans _ _ ih1 ih2 => exact ih1.trans ih2
      | app _ _ ih1 ih2 =>
        rename_i l1a l2a r1a r2a _ _
        rw [List.foldl_append, List.foldl_append, ih1, hfold_shift r1a, hfold_shift r2a, ih2]
      | swap a b =>
        simp only [List.foldl_cons, List.foldl_nil, step, (laurentSeriesRing K).zero_add]
        exact (laurentSeriesRing K).add_comm _ _
      | add_left m1 m2 n =>
        simp only [List.foldl_cons, List.foldl_nil, step, (laurentSeriesRing K).zero_add]
        rw [(powerSeriesToLaurentSeries K).map_add, (laurentSeriesRing K).mul_comm,
            (laurentSeriesRing K).left_distrib,
            (laurentSeriesRing K).mul_comm ((laurentPolyToLaurentSeries K).toFun n),
            (laurentSeriesRing K).mul_comm ((laurentPolyToLaurentSeries K).toFun n)]
      | add_right m n1 n2 =>
        simp only [List.foldl_cons, List.foldl_nil, step, (laurentSeriesRing K).zero_add]
        rw [(laurentPolyToLaurentSeries K).map_add, (laurentSeriesRing K).left_distrib]
      | smul_mid r m n =>
        simp only [List.foldl_cons, List.foldl_nil, step, (laurentSeriesRing K).zero_add]
        rw [(powerSeriesToLaurentSeries K).map_mul, (laurentPolyToLaurentSeries K).map_mul]
        have hr : (powerSeriesToLaurentSeries K).toFun ((polyToPowerSeries K).toFun r) =
            (laurentPolyToLaurentSeries K).toFun ((polyToLaurentPoly K).toFun r) := rfl
        rw [hr, (laurentSeriesRing K).mul_comm ((laurentPolyToLaurentSeries K).toFun ((polyToLaurentPoly K).toFun r))
              ((powerSeriesToLaurentSeries K).toFun m), (laurentSeriesRing K).mul_assoc]
      | zero_left n =>
        simp only [List.foldl_cons, List.foldl_nil, step, (laurentSeriesRing K).zero_add]
        rw [(powerSeriesToLaurentSeries K).map_zero, hmul0l]
      | zero_right m =>
        simp only [List.foldl_cons, List.foldl_nil, step, (laurentSeriesRing K).zero_add]
        rw [(laurentPolyToLaurentSeries K).map_zero, hmul0r])

/-- Canonical multiplication map $k[[t]] \otimes_{k[t]} k[[t]] \to k[[t]]$
    representing the diagonal of the self-intersection
    $\operatorname{Spec} k[[t]] \times_{\operatorname{Spec} k[t]} \operatorname{Spec} k[[t]]$. -/
def selfInterMul (K : FieldK) :
    TensorProd (polyRing K)
      (ringAsMod (polyToPowerSeries K))
      (ringAsMod (polyToPowerSeries K)) →
    (powerSeriesRing K).Carrier :=
  Quot.lift
    (fun l => l.foldl
      (fun acc p => (powerSeriesRing K).add acc ((powerSeriesRing K).mul p.1 p.2))
      (powerSeriesRing K).zero)
    (fun l1 l2 h => by
      let step : (powerSeriesRing K).Carrier →
          ((ringAsMod (polyToPowerSeries K)).Carrier × (ringAsMod (polyToPowerSeries K)).Carrier) →
          (powerSeriesRing K).Carrier :=
        fun acc p => (powerSeriesRing K).add acc ((powerSeriesRing K).mul p.1 p.2)
      have hfold_shift : ∀ (a : List ((ringAsMod (polyToPowerSeries K)).Carrier ×
            (ringAsMod (polyToPowerSeries K)).Carrier))
          (init : (powerSeriesRing K).Carrier),
          List.foldl step init a =
          (powerSeriesRing K).add init (List.foldl step (powerSeriesRing K).zero a) := by
        intro a
        induction a with
        | nil =>
          intro init
          simp only [List.foldl_nil]
          rw [(powerSeriesRing K).add_comm, (powerSeriesRing K).zero_add]
        | cons p t ih =>
          intro init
          simp only [List.foldl_cons]
          rw [ih, ih (step (powerSeriesRing K).zero p)]
          dsimp only [step]
          rw [(powerSeriesRing K).zero_add, (powerSeriesRing K).add_assoc]
      have hmul0r : ∀ a : (powerSeriesRing K).Carrier,
          (powerSeriesRing K).mul a (powerSeriesRing K).zero = (powerSeriesRing K).zero := fun a => by
        have h1 : (powerSeriesRing K).add ((powerSeriesRing K).mul a (powerSeriesRing K).zero)
            ((powerSeriesRing K).mul a (powerSeriesRing K).zero) =
            (powerSeriesRing K).mul a (powerSeriesRing K).zero := by
          rw [← (powerSeriesRing K).left_distrib, (powerSeriesRing K).zero_add]
        have h2 := congrArg ((powerSeriesRing K).add ((powerSeriesRing K).neg ((powerSeriesRing K).mul a (powerSeriesRing K).zero))) h1
        rw [← (powerSeriesRing K).add_assoc, (powerSeriesRing K).add_left_neg, (powerSeriesRing K).zero_add] at h2
        exact h2
      have hmul0l : ∀ a : (powerSeriesRing K).Carrier,
          (powerSeriesRing K).mul (powerSeriesRing K).zero a = (powerSeriesRing K).zero := fun a => by
        rw [(powerSeriesRing K).mul_comm]; exact hmul0r a
      change List.foldl step (powerSeriesRing K).zero l1 = List.foldl step (powerSeriesRing K).zero l2
      induction h with
      | refl _ => rfl
      | symm _ ih => exact ih.symm
      | trans _ _ ih1 ih2 => exact ih1.trans ih2
      | app _ _ ih1 ih2 =>
        rename_i l1a l2a r1a r2a _ _
        rw [List.foldl_append, List.foldl_append, ih1, hfold_shift r1a, hfold_shift r2a, ih2]
      | swap a b =>
        simp only [List.foldl_cons, List.foldl_nil, step, (powerSeriesRing K).zero_add]
        exact (powerSeriesRing K).add_comm _ _
      | add_left m1 m2 n =>
        simp only [List.foldl_cons, List.foldl_nil, step, (powerSeriesRing K).zero_add]
        rw [(powerSeriesRing K).mul_comm, (powerSeriesRing K).left_distrib,
            (powerSeriesRing K).mul_comm n m1, (powerSeriesRing K).mul_comm n m2]
      | add_right m n1 n2 =>
        simp only [List.foldl_cons, List.foldl_nil, step, (powerSeriesRing K).zero_add]
        exact (powerSeriesRing K).left_distrib m n1 n2
      | smul_mid r m n =>
        simp only [List.foldl_cons, List.foldl_nil, step, (powerSeriesRing K).zero_add]
        rw [(powerSeriesRing K).mul_comm ((polyToPowerSeries K).toFun r) m, (powerSeriesRing K).mul_assoc]
      | zero_left n =>
        simp only [List.foldl_cons, List.foldl_nil, step, (powerSeriesRing K).zero_add]
        exact hmul0l n
      | zero_right m =>
        simp only [List.foldl_cons, List.foldl_nil, step, (powerSeriesRing K).zero_add]
        exact hmul0r m)

theorem main :
    -- Part 1: Beauville-Laszlo / Milnor formal excision & flatness over k[t]
    (∀ K : FieldK,
      -- (1a) Ring-level excision sequence 0 → k[t] → k[[t]] ⊕ k[t, t⁻¹] → k((t)) → 0 is exact
      ((∀ p1 p2 : (polyRing K).Carrier,
          (polyToPowerSeries K).toFun p1 = (polyToPowerSeries K).toFun p2 →
          (polyToLaurentPoly K).toFun p1 = (polyToLaurentPoly K).toFun p2 →
          p1 = p2) ∧
       (∀ (f : (powerSeriesRing K).Carrier) (g : (laurentPolyRing K).Carrier),
          (powerSeriesToLaurentSeries K).toFun f = (laurentPolyToLaurentSeries K).toFun g ↔
          ∃ p : (polyRing K).Carrier,
            (polyToPowerSeries K).toFun p = f ∧ (polyToLaurentPoly K).toFun p = g) ∧
       (∀ h : (laurentSeriesRing K).Carrier,
          ∃ (f : (powerSeriesRing K).Carrier) (g : (laurentPolyRing K).Carrier),
            (laurentSeriesRing K).add ((powerSeriesToLaurentSeries K).toFun f)
              ((laurentSeriesRing K).neg ((laurentPolyToLaurentSeries K).toFun g)) = h)) ∧
      -- (1b) Both k[[t]] and k((t)) are flat over k[t]
      (IsFlatOver (ringAsMod (polyToPowerSeries K)) ∧
       IsFlatOver (ringAsMod (polyToLaurentSeries K))) ∧
      -- (1c) For EVERY k[t]-module M, the base-changed excision sequence
      --      0 → M → (M ⊗ k[[t]]) ⊕ (M ⊗ k[t, t⁻¹]) → M ⊗ k((t)) → 0 is exact
      (∀ M : RMod (polyRing K),
        (∀ m1 m2 : M.Carrier,
          iotaFor K M m1 = iotaFor K M m2 →
          iotaLoc K M m1 = iotaLoc K M m2 →
          m1 = m2) ∧
        (∀ (u : (baseChange (polyToPowerSeries K) M).Carrier)
           (v : (baseChange (polyToLaurentPoly K) M).Carrier),
          (jFor K M).toFun u = (jLoc K M).toFun v ↔
          ∃ m : M.Carrier, iotaFor K M m = u ∧ iotaLoc K M m = v) ∧
        (∀ w : (baseChange (polyToLaurentSeries K) M).Carrier,
          ∃ (u : (baseChange (polyToPowerSeries K) M).Carrier)
            (v : (baseChange (polyToLaurentPoly K) M).Carrier),
            (baseChange (polyToLaurentSeries K) M).add ((jFor K M).toFun u)
              ((baseChange (polyToLaurentSeries K) M).neg ((jLoc K M).toFun v)) = w))) ∧
    -- Part 2: Main quasi-isomorphism C(F) → C_for(F) for every quasi-coherent sheaf F on P^1_k
    (∀ (K : FieldK) (F : QCohP1 K),
      -- Chain map commutativity
      (∀ x : F.M_south.Carrier × F.M_north.Carrier,
        dFor F (comp0 F x) = comp1 F (dZar F x)) ∧
      -- H⁰ isomorphism (bijection on kernels)
      ((∀ x1 x2 : F.M_south.Carrier × F.M_north.Carrier,
          dZar F x1 = (baseChange (polyToLaurentPoly K) F.M_north).zero →
          dZar F x2 = (baseChange (polyToLaurentPoly K) F.M_north).zero →
          comp0 F x1 = comp0 F x2 → x1 = x2) ∧
       (∀ y : F.M_south.Carrier × (baseChange (polyToPowerSeries K) F.M_north).Carrier,
          dFor F y = (baseChange (polyToLaurentSeries K) F.M_north).zero →
          ∃ x : F.M_south.Carrier × F.M_north.Carrier,
            dZar F x = (baseChange (polyToLaurentPoly K) F.M_north).zero ∧
            comp0 F x = y)) ∧
      -- H¹ isomorphism (bijection on cokernels)
      ((∀ v : (baseChange (polyToLaurentPoly K) F.M_north).Carrier,
          (∃ y : F.M_south.Carrier × (baseChange (polyToPowerSeries K) F.M_north).Carrier,
            dFor F y = comp1 F v) →
          ∃ x : F.M_south.Carrier × F.M_north.Carrier, dZar F x = v) ∧
       (∀ w : (baseChange (polyToLaurentSeries K) F.M_north).Carrier,
          ∃ (v : (baseChange (polyToLaurentPoly K) F.M_north).Carrier)
            (y : F.M_south.Carrier × (baseChange (polyToPowerSeries K) F.M_north).Carrier),
            (baseChange (polyToLaurentSeries K) F.M_north).add (comp1 F v) (dFor F y) = w))) ∧
    -- Part 3 (EDIT Part A): Spec k[[t]] ×_{P^1_k} Spec k[x] ≅ Spec k((t)) IS true
    (∀ K : FieldK,
      (∀ x y, fiberProdMul K x = fiberProdMul K y → x = y) ∧
      (∀ h : (laurentSeriesRing K).Carrier, ∃ x, fiberProdMul K x = h)) ∧
    -- Part 4 (EDIT Part B): Spec k[[t]] → P^1_k is NOT a monomorphism
    -- (k[[t]] ⊗_{k[t]} k[[t]] → k[[t]] has nontrivial kernel, so C_for is not the fpqc Čech complex)
    (∀ K : FieldK,
      ∃ z : TensorProd (polyRing K)
          (ringAsMod (polyToPowerSeries K))
          (ringAsMod (polyToPowerSeries K)),
        z ≠ (tensorMod (polyRing K)
              (ringAsMod (polyToPowerSeries K))
              (ringAsMod (polyToPowerSeries K))).zero ∧
        selfInterMul K z = (powerSeriesRing K).zero) := by
  sorry

end OMA.S_mo_378346
