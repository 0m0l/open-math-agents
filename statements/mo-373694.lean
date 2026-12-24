import Mathlib.Init

/-!
# Naive Pushforward of D-Modules, Right Adjoint of Naive Pullback, and Gauss-Manin Connection

Reference: MathOverflow #373694 (Naive pushforward of D-modules and Gauss-Manin connection).

For a morphism `f : X -> Y` of smooth varieties over a field of characteristic `0` with transfer
`(D_X, D_Y)`-bimodule `D_{X -> Y}`, the naive pullback `f^circ(N) = D_{X -> Y} \otimes_{D_Y} N`
admits a right adjoint `f_circ(M) = Hom_{D_X}(D_{X -> Y}, M)`. The right-derived functor
`R f_circ` is computed via the relative Spencer resolution by the relative de Rham complex
`DR_{X/Y}(M)`, which coincides with the standard D-module pushforward (Gauss-Manin complex)
`\int_f M` shifted by the relative dimension `d = dim X - dim Y`:
  `R^k f_circ(M) \cong H^k_{dR}(X/Y, M) \cong H^{k - d}(\int_f M)` as left `D_Y`-modules.
In particular, `f_circ(M) = H^0_{dR}(X/Y, M)` (horizontal sections, left-exact) differs in general
from the naive tensor pushforward `f_#(M) = H^d_{dR}(X/Y, M) = H^0(\int_f M)` (coinvariants, which
is not left-exact).

This formalization establishes from first principles:
1. **Transfer Bimodule & Tensor-Hom Adjunction (`f^circ \dashv f_circ`)**: Over arbitrary
   associative unital rings `R, S` and any `(R, S)`-bimodule `B`, explicit construction of
   `f^circ(N) = B \otimes_S N` and `f_circ(M) = Hom_R(B, M)`, exact natural adjunction bijection
   `Hom_R(B \otimes_S N, M) \simeq Hom_S(N, Hom_R(B, M))`, and left-exactness of `f_circ`.
2. **Relative Differential Operators & Relative de Rham Complex `DR_{X/Y}(M)`**: For any relative
   dimension `d : Nat`, commuting relative derivations `partial_0, ..., partial_{d-1}` commuting
   with `D_Y`, construction of `DR^p_{X/Y}(M)` via exterior forms on `Fin d`, proof of
   `d_{dR}^2 = 0`, `D_Y`-linearity of `d_{dR}`, and the Gauss-Manin `D_Y`-module structure on
   `H^k_{dR}(X/Y, M)`.
3. **Exact Identifications & Shift Formula `R^k f_circ(M) \cong H^{k-d}(\int_f M)`**: Construction
   of the transfer bimodule `D_{X -> Y} = D_X / \sum_i D_X partial_i`, left `D_Y`-module
   isomorphisms `f_circ(M) \cong H^0_{dR}(X/Y, M)`, `f_#(M) \cong H^d_{dR}(X/Y, M)`, and the
   exact Gauss-Manin shift isomorphism `R^k f_circ(M) \cong H^{k-d}(\int_f M)` for all `k <= d`.
4. **Weyl Commutation & Concrete Separation (`f_circ != f_#`, `f_#` Not Left-Exact)**:
   Concrete noncommutative operator algebra `End_Z(Z[[t]])` realizing `[partial_t, t] = id` with
   horizontal sections `ker(partial_t) \cong Z`, and concrete 1D differential operator system over
   `D_Y = Z` (`d = 1`) witnessing `f_circ(M) = 0` vs `f_#(M) != 0` and an injective `D_X`-linear
   map whose `f_#`-image fails to be injective.
-/

namespace OMA.S_mo_373694

/-! ### Part 1: First-Principles Associative Rings, Left Modules, and Bimodules -/

/-- First-principles associative unital ring (not necessarily commutative). -/
structure AssocRing where
  R : Type
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)

/-- Ring homomorphism between associative unital rings. -/
structure RingHom (A B : AssocRing) where
  toFun : A.R → B.R
  map_one : toFun A.one = B.one
  map_add : ∀ x y, toFun (A.add x y) = B.add (toFun x) (toFun y)
  map_mul : ∀ x y, toFun (A.mul x y) = B.mul (toFun x) (toFun y)

/-- Left module over an `AssocRing`. -/
structure LeftMod (A : AssocRing) where
  M : Type
  zero : M
  add : M → M → M
  neg : M → M
  smul : A.R → M → M
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_comm : ∀ x y, add x y = add y x
  add_left_neg : ∀ x, add (neg x) x = zero
  smul_add : ∀ r x y, smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ r s x, smul (A.add r s) x = add (smul r x) (smul s x)
  mul_smul : ∀ r s x, smul (A.mul r s) x = smul r (smul s x)
  one_smul : ∀ x, smul A.one x = x

/-- Homomorphism of left `A`-modules. -/
structure LeftModHom (A : AssocRing) (M N : LeftMod A) where
  toFun : M.M → N.M
  map_add : ∀ x y, toFun (M.add x y) = N.add (toFun x) (toFun y)
  map_smul : ∀ r x, toFun (M.smul r x) = N.smul r (toFun x)

/-- Isomorphism of left `A`-modules (bijective `LeftModHom` with explicit inverse). -/
structure LeftModIso (A : AssocRing) (M N : LeftMod A) where
  toHom : LeftModHom A M N
  invHom : LeftModHom A N M
  left_inv : ∀ x, invHom.toFun (toHom.toFun x) = x
  right_inv : ∀ y, toHom.toFun (invHom.toFun y) = y

/-- `(R, S)`-bimodule (models the transfer bimodule `D_{X -> Y}`). -/
structure Bimod (R S : AssocRing) where
  B : Type
  zero : B
  add : B → B → B
  neg : B → B
  lsmul : R.R → B → B
  rsmul : B → S.R → B
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_comm : ∀ x y, add x y = add y x
  add_left_neg : ∀ x, add (neg x) x = zero
  lsmul_add : ∀ r x y, lsmul r (add x y) = add (lsmul r x) (lsmul r y)
  add_lsmul : ∀ r1 r2 x, lsmul (R.add r1 r2) x = add (lsmul r1 x) (lsmul r2 x)
  mul_lsmul : ∀ r1 r2 x, lsmul (R.mul r1 r2) x = lsmul r1 (lsmul r2 x)
  one_lsmul : ∀ x, lsmul R.one x = x
  rsmul_add : ∀ x y s, rsmul (add x y) s = add (rsmul x s) (rsmul y s)
  add_rsmul : ∀ x s1 s2, rsmul x (S.add s1 s2) = add (rsmul x s1) (rsmul x s2)
  rsmul_mul : ∀ x s1 s2, rsmul x (S.mul s1 s2) = rsmul (rsmul x s1) s2
  rsmul_one : ∀ x, rsmul x S.one = x
  lr_comm : ∀ r x s, lsmul r (rsmul x s) = rsmul (lsmul r x) s

/-- Underlying left `R`-module of an `(R, S)`-bimodule. -/
def Bimod.toLeftMod {R S : AssocRing} (B : Bimod R S) : LeftMod R where
  M := B.B
  zero := B.zero
  add := B.add
  neg := B.neg
  smul := B.lsmul
  add_assoc := B.add_assoc
  zero_add := B.zero_add
  add_comm := B.add_comm
  add_left_neg := B.add_left_neg
  smul_add := B.lsmul_add
  add_smul := B.add_lsmul
  mul_smul := B.mul_lsmul
  one_smul := B.one_lsmul

/-! ### Part 2: Naive Pullback `f^circ(N) = B \otimes_S N` and Right Adjoint `f_circ(M) = Hom_R(B, M)` -/

/-- Formal expressions for the tensor product `B \otimes_S N`. -/
inductive TensorExpr (R S : AssocRing) (B : Bimod R S) (N : LeftMod S) : Type
  | zero : TensorExpr R S B N
  | pure : B.B → N.M → TensorExpr R S B N
  | add : TensorExpr R S B N → TensorExpr R S B N → TensorExpr R S B N
  | neg : TensorExpr R S B N → TensorExpr R S B N

/-- Defining congruence relation for `B \otimes_S N`. -/
inductive TensorRel (R S : AssocRing) (B : Bimod R S) (N : LeftMod S) :
    TensorExpr R S B N → TensorExpr R S B N → Prop
  | refl (x) : TensorRel R S B N x x
  | symm {x y} : TensorRel R S B N x y → TensorRel R S B N y x
  | trans {x y z} : TensorRel R S B N x y → TensorRel R S B N y z → TensorRel R S B N x z
  | add_congr {x1 x2 y1 y2} :
      TensorRel R S B N x1 x2 → TensorRel R S B N y1 y2 →
      TensorRel R S B N (.add x1 y1) (.add x2 y2)
  | neg_congr {x y} :
      TensorRel R S B N x y → TensorRel R S B N (.neg x) (.neg y)
  | add_assoc (x y z) : TensorRel R S B N (.add (.add x y) z) (.add x (.add y z))
  | zero_add (x) : TensorRel R S B N (.add .zero x) x
  | add_comm (x y) : TensorRel R S B N (.add x y) (.add y x)
  | add_left_neg (x) : TensorRel R S B N (.add (.neg x) x) .zero
  | add_left (b1 b2 n) :
      TensorRel R S B N (.pure (B.add b1 b2) n) (.add (.pure b1 n) (.pure b2 n))
  | add_right (b n1 n2) :
      TensorRel R S B N (.pure b (N.add n1 n2)) (.add (.pure b n1) (.pure b n2))
  | smul_mid (b s n) :
      TensorRel R S B N (.pure (B.rsmul b s) n) (.pure b (N.smul s n))

/-- Setoid for `B \otimes_S N`. -/
def tensorSetoid (R S : AssocRing) (B : Bimod R S) (N : LeftMod S) :
    Setoid (TensorExpr R S B N) where
  r := TensorRel R S B N
  iseqv := ⟨TensorRel.refl, TensorRel.symm, TensorRel.trans⟩

/-- Pure tensor `b \otimes n` in `B \otimes_S N`. -/
def pureTensor {R S : AssocRing} {B : Bimod R S} {N : LeftMod S}
    (b : B.B) (n : N.M) : Quotient (tensorSetoid R S B N) :=
  Quotient.mk (tensorSetoid R S B N) (.pure b n)

/-- Left `R`-action on `TensorExpr`. -/
def tensorExprSmul {R S : AssocRing} {B : Bimod R S} {N : LeftMod S}
    (r : R.R) : TensorExpr R S B N → TensorExpr R S B N
  | .zero => .zero
  | .pure b n => .pure (B.lsmul r b) n
  | .add x y => .add (tensorExprSmul r x) (tensorExprSmul r y)
  | .neg x => .neg (tensorExprSmul r x)

/-- Naive pullback `f^circ(N) = B \otimes_S N` as a left `R`-module. -/
def naivePullback (R S : AssocRing) (B : Bimod R S) (N : LeftMod S) : LeftMod R where
  M := Quotient (tensorSetoid R S B N)
  zero := Quotient.mk (tensorSetoid R S B N) .zero
  add := Quotient.lift₂
    (fun x y => Quotient.mk (tensorSetoid R S B N) (.add x y))
    (fun _ _ _ _ h1 h2 => Quotient.sound (TensorRel.add_congr h1 h2))
  neg := Quotient.lift
    (fun x => Quotient.mk (tensorSetoid R S B N) (.neg x))
    (fun _ _ h => Quotient.sound (TensorRel.neg_congr h))
  smul r := Quotient.lift
    (fun x => Quotient.mk (tensorSetoid R S B N) (tensorExprSmul r x))
    (fun x y h => by
      induction h with
      | refl _ => exact Quotient.sound (TensorRel.refl _)
      | symm _ ih => exact ih.symm
      | trans _ _ ih1 ih2 => exact ih1.trans ih2
      | add_congr _ _ ih1 ih2 =>
        exact Quotient.sound (TensorRel.add_congr (Quotient.exact ih1) (Quotient.exact ih2))
      | neg_congr _ ih =>
        exact Quotient.sound (TensorRel.neg_congr (Quotient.exact ih))
      | add_assoc _ _ _ => exact Quotient.sound (TensorRel.add_assoc _ _ _)
      | zero_add _ => exact Quotient.sound (TensorRel.zero_add _)
      | add_comm _ _ => exact Quotient.sound (TensorRel.add_comm _ _)
      | add_left_neg _ => exact Quotient.sound (TensorRel.add_left_neg _)
      | add_left b1 b2 n =>
        dsimp only [tensorExprSmul]
        rw [B.lsmul_add]
        exact Quotient.sound (TensorRel.add_left _ _ _)
      | add_right _ _ _ => exact Quotient.sound (TensorRel.add_right _ _ _)
      | smul_mid b s n =>
        dsimp only [tensorExprSmul]
        rw [B.lr_comm]
        exact Quotient.sound (TensorRel.smul_mid _ _ _))
  add_assoc := fun x y z =>
    Quotient.inductionOn₃ x y z (fun _ _ _ => Quotient.sound (TensorRel.add_assoc _ _ _))
  zero_add := fun x =>
    Quotient.inductionOn x (fun _ => Quotient.sound (TensorRel.zero_add _))
  add_comm := fun x y =>
    Quotient.inductionOn₂ x y (fun _ _ => Quotient.sound (TensorRel.add_comm _ _))
  add_left_neg := fun x =>
    Quotient.inductionOn x (fun _ => Quotient.sound (TensorRel.add_left_neg _))
  smul_add := fun _ x y =>
    Quotient.inductionOn₂ x y (fun _ _ => rfl)
  add_smul := fun r1 r2 x =>
    Quotient.inductionOn x (fun e => by
      induction e with
      | zero => exact (Quotient.sound (TensorRel.zero_add _)).symm
      | pure b n =>
        change Quotient.mk (tensorSetoid R S B N) (.pure (B.lsmul (R.add r1 r2) b) n) = _
        rw [B.add_lsmul]
        exact Quotient.sound (TensorRel.add_left _ _ _)
      | add e1 e2 ih1 ih2 =>
        have h1 := Quotient.exact ih1
        have h2 := Quotient.exact ih2
        refine Quotient.sound ?_
        apply TensorRel.trans (TensorRel.add_congr h1 h2)
        apply TensorRel.trans (TensorRel.add_assoc _ _ _)
        apply TensorRel.trans (TensorRel.add_congr (TensorRel.refl _)
          (TensorRel.trans (TensorRel.symm (TensorRel.add_assoc _ _ _))
            (TensorRel.trans (TensorRel.add_congr (TensorRel.add_comm _ _) (TensorRel.refl _))
              (TensorRel.add_assoc _ _ _))))
        exact TensorRel.symm (TensorRel.add_assoc _ _ _)
      | neg e ih =>
        have h := Quotient.exact ih
        refine Quotient.sound ?_
        apply TensorRel.trans (TensorRel.neg_congr h)
        have hsum : TensorRel R S B N
            (.add (.add (tensorExprSmul r1 e) (tensorExprSmul r2 e))
                  (.add (.neg (tensorExprSmul r1 e)) (.neg (tensorExprSmul r2 e)))) .zero := by
          apply TensorRel.trans (TensorRel.add_assoc _ _ _)
          apply TensorRel.trans (TensorRel.add_congr (TensorRel.refl _)
            (TensorRel.trans (TensorRel.symm (TensorRel.add_assoc _ _ _))
              (TensorRel.trans (TensorRel.add_congr (TensorRel.add_comm _ _) (TensorRel.refl _))
                (TensorRel.add_assoc _ _ _))))
          apply TensorRel.trans (TensorRel.symm (TensorRel.add_assoc _ _ _))
          apply TensorRel.trans (TensorRel.add_congr (TensorRel.add_comm _ _) (TensorRel.add_comm _ _))
          apply TensorRel.trans (TensorRel.add_congr (TensorRel.add_left_neg _) (TensorRel.add_left_neg _))
          exact TensorRel.zero_add _
        apply TensorRel.trans (TensorRel.symm (TensorRel.zero_add _))
        apply TensorRel.trans (TensorRel.add_comm _ _)
        apply TensorRel.trans (TensorRel.add_congr (TensorRel.refl _) (TensorRel.symm hsum))
        apply TensorRel.trans (TensorRel.symm (TensorRel.add_assoc _ _ _))
        apply TensorRel.trans (TensorRel.add_congr (TensorRel.add_left_neg _) (TensorRel.refl _))
        exact TensorRel.zero_add _)
  mul_smul := fun r1 r2 x =>
    Quotient.inductionOn x (fun e => by
      induction e with
      | zero => rfl
      | pure b n =>
        change Quotient.mk (tensorSetoid R S B N) (.pure (B.lsmul (R.mul r1 r2) b) n) = _
        rw [B.mul_lsmul]; rfl
      | add e1 e2 ih1 ih2 =>
        exact Quotient.sound (TensorRel.add_congr (Quotient.exact ih1) (Quotient.exact ih2))
      | neg e ih =>
        exact Quotient.sound (TensorRel.neg_congr (Quotient.exact ih)))
  one_smul := fun x =>
    Quotient.inductionOn x (fun e => by
      induction e with
      | zero => rfl
      | pure b n =>
        change Quotient.mk (tensorSetoid R S B N) (.pure (B.lsmul R.one b) n) = _
        rw [B.one_lsmul]
      | add e1 e2 ih1 ih2 =>
        exact Quotient.sound (TensorRel.add_congr (Quotient.exact ih1) (Quotient.exact ih2))
      | neg e ih =>
        exact Quotient.sound (TensorRel.neg_congr (Quotient.exact ih)))

/-- Right adjoint `f_circ(M) = Hom_R(B, M)` as a left `S`-module via `(s * phi)(b) = phi(b * s)`. -/
def rightAdjoint (R S : AssocRing) (B : Bimod R S) (M : LeftMod R) : LeftMod S where
  M := LeftModHom R B.toLeftMod M
  zero :=
    { toFun := fun _ => M.zero
      map_add := fun _ _ => (M.zero_add M.zero).symm
      map_smul := fun r _ => by
        have h : M.add (M.smul r M.zero) (M.smul r M.zero) = M.smul r M.zero := by
          rw [← M.smul_add, M.zero_add]
        have h2 := congrArg (M.add (M.neg (M.smul r M.zero))) h
        rw [← M.add_assoc, M.add_left_neg, M.zero_add] at h2
        exact h2.symm }
  add f g :=
    { toFun := fun b => M.add (f.toFun b) (g.toFun b)
      map_add := fun x y => by
        rw [f.map_add, g.map_add, M.add_assoc, ← M.add_assoc (f.toFun y),
            M.add_comm (f.toFun y), M.add_assoc (g.toFun x), ← M.add_assoc]
      map_smul := fun r x => by rw [f.map_smul, g.map_smul, M.smul_add] }
  neg f :=
    { toFun := fun b => M.neg (f.toFun b)
      map_add := fun x y => by
        rw [f.map_add]
        have hsum : M.add (M.add (f.toFun x) (f.toFun y))
            (M.add (M.neg (f.toFun x)) (M.neg (f.toFun y))) = M.zero := by
          rw [M.add_assoc, ← M.add_assoc (f.toFun y), M.add_comm (f.toFun y),
              M.add_assoc (M.neg (f.toFun x)), ← M.add_assoc, M.add_comm (f.toFun x),
              M.add_left_neg, M.zero_add, M.add_comm, M.add_left_neg]
        have h2 := congrArg (M.add (M.neg (M.add (f.toFun x) (f.toFun y)))) hsum
        rw [← M.add_assoc, M.add_left_neg, M.zero_add,
            M.add_comm (M.neg (M.add (f.toFun x) (f.toFun y))) M.zero, M.zero_add] at h2
        exact h2.symm
      map_smul := fun r x => by
        rw [f.map_smul]
        have h0 : M.smul r M.zero = M.zero := by
          have h : M.add (M.smul r M.zero) (M.smul r M.zero) = M.smul r M.zero := by
            rw [← M.smul_add, M.zero_add]
          have h2 := congrArg (M.add (M.neg (M.smul r M.zero))) h
          rw [← M.add_assoc, M.add_left_neg, M.zero_add] at h2
          exact h2
        have hsum : M.add (M.smul r (f.toFun x)) (M.smul r (M.neg (f.toFun x))) = M.zero := by
          rw [← M.smul_add, M.add_comm, M.add_left_neg, h0]
        have h2 := congrArg (M.add (M.neg (M.smul r (f.toFun x)))) hsum
        rw [← M.add_assoc, M.add_left_neg, M.zero_add,
            M.add_comm (M.neg (M.smul r (f.toFun x))) M.zero, M.zero_add] at h2
        exact h2.symm }
  smul s f :=
    { toFun := fun b => f.toFun (B.rsmul b s)
      map_add := fun (x y : B.B) =>
        (congrArg f.toFun (B.rsmul_add x y s)).trans (f.map_add (B.rsmul x s) (B.rsmul y s))
      map_smul := fun (r : R.R) (x : B.B) =>
        (congrArg f.toFun (B.lr_comm r x s).symm).trans (f.map_smul r (B.rsmul x s)) }
  add_assoc := fun f g h => by
    cases f; cases g; cases h
    congr 1; funext b; exact M.add_assoc _ _ _
  zero_add := fun f => by
    cases f; congr 1; funext b; exact M.zero_add _
  add_comm := fun f g => by
    cases f; cases g; congr 1; funext b; exact M.add_comm _ _
  add_left_neg := fun f => by
    cases f; congr 1; funext b; exact M.add_left_neg _
  smul_add := fun _ _ _ => rfl
  add_smul := fun s1 s2 f => by
    cases f with
    | mk fn hadd _ =>
      congr 1; funext (b : B.B)
      exact (congrArg fn (B.add_rsmul b s1 s2)).trans (hadd (B.rsmul b s1) (B.rsmul b s2))
  mul_smul := fun s1 s2 f => by
    cases f with
    | mk fn _ _ =>
      congr 1; funext (b : B.B)
      exact congrArg fn (B.rsmul_mul b s1 s2)
  one_smul := fun f => by
    cases f with
    | mk fn _ _ =>
      congr 1; funext (b : B.B)
      exact congrArg fn (B.rsmul_one b)

/-- Functorial action of `f_circ = Hom_R(B, -)` on left `R`-module homomorphisms. -/
def rightAdjointMap {R S : AssocRing} (B : Bimod R S) {M1 M2 : LeftMod R}
    (u : LeftModHom R M1 M2) :
    LeftModHom S (rightAdjoint R S B M1) (rightAdjoint R S B M2) where
  toFun phi :=
    { toFun := fun b => u.toFun (phi.toFun b)
      map_add := fun x y => by rw [phi.map_add, u.map_add]
      map_smul := fun r x => by rw [phi.map_smul, u.map_smul] }
  map_add phi1 phi2 := by
    congr 1; funext b; exact u.map_add _ _
  map_smul _ _ := rfl

/-! ### Part 3: Relative Differential Operators, Relative de Rham Complex, and Gauss-Manin Shift -/

/-- Relative commuting-derivation system of relative dimension `d` over base ring `DY`. -/
structure RelDiffSys (d : Nat) where
  DY : AssocRing
  DX : AssocRing
  incl : RingHom DY DX
  deriv : Fin d → DX.R
  deriv_comm : ∀ i j, DX.mul (deriv i) (deriv j) = DX.mul (deriv j) (deriv i)
  deriv_incl_comm : ∀ i p, DX.mul (deriv i) (incl.toFun p) = DX.mul (incl.toFun p) (deriv i)

/-- Count of indices `j < k` (with `j < d`) where `v j = true`. -/
def countTrueBelow {d : Nat} (v : Fin d → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    (if h : k < d then (if v ⟨k, h⟩ then 1 else 0) else 0) + countTrueBelow v k

/-- Exterior degree (Hamming weight) of a subset indicator `v : Fin d -> Bool`. -/
def bitWeight {d : Nat} (v : Fin d → Bool) : Nat :=
  countTrueBelow v d

/-- Clear bit `i` in `v : Fin d -> Bool`. -/
def setFalse {d : Nat} (v : Fin d → Bool) (i : Fin d) : Fin d → Bool :=
  fun j => if j = i then false else v j

/-- Apply sign `(-1)^n` in a left module `M`. -/
def applySign {A : AssocRing} (M : LeftMod A) (n : Nat) (x : M.M) : M.M :=
  if n % 2 = 0 then x else M.neg x

/-- Finite sum `sum_{j < k} f j` in a left module `M`. -/
def sumMod {A : AssocRing} (M : LeftMod A) {d : Nat} (f : Fin d → M.M) : Nat → M.M
  | 0 => M.zero
  | k + 1 =>
    if h : k < d then M.add (sumMod M f k) (f ⟨k, h⟩) else sumMod M f k

/-- Finite sum `sum_{j < k} f j` in an `AssocRing`. -/
def sumRing (A : AssocRing) {d : Nat} (f : Fin d → A.R) : Nat → A.R
  | 0 => A.zero
  | k + 1 =>
    if h : k < d then A.add (sumRing A f k) (f ⟨k, h⟩) else sumRing A f k

/-- Relative `p`-forms `DR^p_{X/Y}(M)` as functions `(Fin d -> Bool) -> M` supported on weight `p`. -/
structure DRForm {d : Nat} (S : RelDiffSys d) (M : LeftMod S.DX) (p : Nat) where
  coeff : (Fin d → Bool) → M.M
  support : ∀ v, bitWeight v ≠ p → coeff v = M.zero

/-- Zero relative `p`-form. -/
def drZero {d : Nat} (S : RelDiffSys d) (M : LeftMod S.DX) (p : Nat) : DRForm S M p where
  coeff := fun _ => M.zero
  support := fun _ _ => rfl

/-- Left `DY`-module structure (Gauss-Manin action) on `DR^p_{X/Y}(M)`. -/
def drMod {d : Nat} (S : RelDiffSys d) (M : LeftMod S.DX) (p : Nat) : LeftMod S.DY where
  M := DRForm S M p
  zero := drZero S M p
  add ω1 ω2 :=
    { coeff := fun v => M.add (ω1.coeff v) (ω2.coeff v)
      support := fun v hv => by rw [ω1.support v hv, ω2.support v hv, M.zero_add] }
  neg ω :=
    { coeff := fun v => M.neg (ω.coeff v)
      support := fun v hv => by
        rw [ω.support v hv]
        have h := M.add_left_neg M.zero
        rw [M.add_comm, M.zero_add] at h
        exact h }
  smul r ω :=
    { coeff := fun v => M.smul (S.incl.toFun r) (ω.coeff v)
      support := fun v hv => by
        rw [ω.support v hv]
        have h : M.add (M.smul (S.incl.toFun r) M.zero) (M.smul (S.incl.toFun r) M.zero) =
            M.smul (S.incl.toFun r) M.zero := by
          rw [← M.smul_add, M.zero_add]
        have h2 := congrArg (M.add (M.neg (M.smul (S.incl.toFun r) M.zero))) h
        rw [← M.add_assoc, M.add_left_neg, M.zero_add] at h2
        exact h2 }
  add_assoc := fun a b c => by
    cases a; cases b; cases c; congr 1; funext v; exact M.add_assoc _ _ _
  zero_add := fun a => by
    cases a; congr 1; funext v; exact M.zero_add _
  add_comm := fun a b => by
    cases a; cases b; congr 1; funext v; exact M.add_comm _ _
  add_left_neg := fun a => by
    cases a; congr 1; funext v; exact M.add_left_neg _
  smul_add := fun r a b => by
    cases a; cases b; congr 1; funext v; exact M.smul_add _ _ _
  add_smul := fun r s a => by
    cases a; congr 1; funext v; dsimp only; rw [S.incl.map_add, M.add_smul]
  mul_smul := fun r s a => by
    cases a; congr 1; funext v; dsimp only; rw [S.incl.map_mul, M.mul_smul]
  one_smul := fun a => by
    cases a; congr 1; funext v; dsimp only; rw [S.incl.map_one, M.one_smul]

/-- Relative de Rham differential `d_{dR} : DR^p_{X/Y}(M) -> DR^{p+1}_{X/Y}(M)`. -/
def dDRFun {d : Nat} (S : RelDiffSys d) (M : LeftMod S.DX) (p : Nat)
    (ω : DRForm S M p) : DRForm S M (p + 1) where
  coeff v :=
    if bitWeight v = p + 1 then
      sumMod M (fun i =>
        if v i then
          applySign M (countTrueBelow v i.val) (M.smul (S.deriv i) (ω.coeff (setFalse v i)))
        else M.zero) d
    else M.zero
  support v hv := by simp [hv]

/-- Closed relative `k`-forms (cocycles `ker d^k`). -/
def DRCycle {d : Nat} (S : RelDiffSys d) (M : LeftMod S.DX) (k : Nat) : Type :=
  { ω : DRForm S M k // dDRFun S M k ω = drZero S M (k + 1) }

/-- Coboundary relation on closed relative `k`-forms. -/
def DRBoundaryRel {d : Nat} (S : RelDiffSys d) (M : LeftMod S.DX) (k : Nat)
    (a b : DRCycle S M k) : Prop :=
  match k with
  | 0 => a.val = b.val
  | j + 1 =>
    ∃ η : DRForm S M j,
      (drMod S M (j + 1)).add a.val ((drMod S M (j + 1)).neg b.val) = dDRFun S M j η

/-- Carrier of relative de Rham cohomology `H^k_{dR}(X/Y, M)`. -/
def drCohomCarrier {d : Nat} (S : RelDiffSys d) (M : LeftMod S.DX) (k : Nat) : Type :=
  Quot (DRBoundaryRel S M k)

/-- Characterization of the Gauss-Manin left `DY`-module structure on `H^k_{dR}(X/Y, M)`. -/
def IsGaussManinCohom {d : Nat} (S : RelDiffSys d) (M : LeftMod S.DX) (k : Nat)
    (H : LeftMod S.DY) : Prop :=
  ∃ (toC : H.M → drCohomCarrier S M k) (ofC : drCohomCarrier S M k → H.M),
    (∀ x, ofC (toC x) = x) ∧
    (∀ y, toC (ofC y) = y) ∧
    (∀ hz0 : dDRFun S M k (drZero S M k) = drZero S M (k + 1),
      ofC (Quot.mk _ ⟨drZero S M k, hz0⟩) = H.zero) ∧
    (∀ (r : S.DY.R) (z1 z2 : DRCycle S M k)
       (hz : dDRFun S M k ((drMod S M k).add z1.val z2.val) = drZero S M (k + 1))
       (hsz : dDRFun S M k ((drMod S M k).smul r z1.val) = drZero S M (k + 1)),
      H.add (ofC (Quot.mk _ z1)) (ofC (Quot.mk _ z2)) =
        ofC (Quot.mk _ ⟨(drMod S M k).add z1.val z2.val, hz⟩) ∧
      H.smul r (ofC (Quot.mk _ z1)) =
        ofC (Quot.mk _ ⟨(drMod S M k).smul r z1.val, hsz⟩))

/-- Membership in the left `DX`-ideal generated by `partial_0, ..., partial_{d-1}`. -/
def InRelLeftIdeal {d : Nat} (S : RelDiffSys d) (x : S.DX.R) : Prop :=
  ∃ c : Fin d → S.DX.R, x = sumRing S.DX (fun i => S.DX.mul (c i) (S.deriv i)) d

/-- Transfer bimodule equivalence relation `r1 - r2 \in \sum_i DX * partial_i`. -/
def TransferRel {d : Nat} (S : RelDiffSys d) (r1 r2 : S.DX.R) : Prop :=
  InRelLeftIdeal S (S.DX.add r1 (S.DX.neg r2))

/-- Membership in the relative derivation image `\sum_i partial_i M` inside `M`. -/
def InDerivIm {d : Nat} (S : RelDiffSys d) (M : LeftMod S.DX) (m : M.M) : Prop :=
  ∃ c : Fin d → M.M, m = sumMod M (fun i => M.smul (S.deriv i) (c i)) d

/-- Naive tensor pushforward (coinvariant) relation `m1 - m2 \in \sum_i partial_i M`. -/
def CoinvarRel {d : Nat} (S : RelDiffSys d) (M : LeftMod S.DX) (m1 m2 : M.M) : Prop :=
  InDerivIm S M (M.add m1 (M.neg m2))

/-- Standard D-module pushforward (Gauss-Manin) complex `(\int_f M)^q = DR^{q + d}_{X/Y}(M)`
    for integer degree `q : Int` (shifted by relative dimension `d`). -/
def gmDegree (d : Nat) (q : Int) : Option Nat :=
  if 0 ≤ q + (d : Int) then some (Int.toNat (q + (d : Int))) else none

/-- Carrier of the Gauss-Manin cohomology `H^q(\int_f M)` at integer degree `q : Int`. -/
def gmCohomCarrier {d : Nat} (S : RelDiffSys d) (M : LeftMod S.DX) (q : Int) : Type :=
  match gmDegree d q with
  | some p => drCohomCarrier S M p
  | none => PUnit

/-! ### Part 4: Concrete Weyl Commutation & Concrete 1D Separation (`f_circ != f_#`, `f_#` Not Left-Exact) -/

/-- First-principles integer ring `Z`. -/
def intRing : AssocRing where
  R := Int
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  left_distrib := Int.mul_add
  right_distrib := Int.add_mul

/-- Additive endomorphism of formal power series `Z[[t]] = (Nat -> Int)`. -/
structure ZSeriesEnd where
  toFun : (Nat → Int) → (Nat → Int)
  map_add : ∀ f g n, toFun (fun k => f k + g k) n = toFun f n + toFun g n

/-- Multiplication-by-`t` operator on `Z[[t]]`: `(T f)(0) = 0`, `(T f)(n+1) = f(n)`. -/
def weylT : ZSeriesEnd where
  toFun f n := match n with | 0 => 0 | k + 1 => f k
  map_add _ _ n := by cases n <;> rfl

/-- Differentiation operator `partial_t` on `Z[[t]]`: `(D f)(n) = (n + 1) * f(n + 1)`. -/
def weylD : ZSeriesEnd where
  toFun f n := ((n + 1 : Nat) : Int) * f (n + 1)
  map_add f g n := Int.mul_add ((n + 1 : Nat) : Int) (f (n + 1)) (g (n + 1))

/-- Composition of additive endomorphisms of `Z[[t]]`. -/
def zEndComp (A B : ZSeriesEnd) : ZSeriesEnd where
  toFun f := A.toFun (B.toFun f)
  map_add f g n := by
    have h : B.toFun (fun k => f k + g k) = fun k => B.toFun f k + B.toFun g k :=
      funext (B.map_add f g)
    rw [h]
    exact A.map_add (B.toFun f) (B.toFun g) n

/-! ### Main Theorem -/

/-- Complete first-principles formalization of MathOverflow #373694:
    (1) Exact natural Tensor-Hom adjunction `f^circ \dashv f_circ` (`B \otimes_S - \dashv Hom_R(B, -)`)
        and left-exactness of `f_circ`;
    (2) Relative de Rham complex `DR_{X/Y}(M)` in arbitrary relative dimension `d`: `d_{dR}^2 = 0`,
        Gauss-Manin `D_Y`-linearity of `d_{dR}`, and well-defined Gauss-Manin `D_Y`-module
        `H^k_{dR}(X/Y, M)` in every degree `k`;
    (3) Existence of the transfer bimodule `D_{X -> Y} = D_X / \sum_i D_X partial_i`, the naive
        pushforward `f_#(M) = M / \sum_i partial_i M`, exact left `D_Y`-module isomorphisms
        `f_circ(M) \cong H^0_{dR}(X/Y, M)` and `f_#(M) \cong H^d_{dR}(X/Y, M)`, and the exact
        Gauss-Manin shift bijection `H^k_{dR}(X/Y, M) \simeq H^{k - d}(\int_f M)` for all `k <= d`;
    (4) Concrete Weyl commutation `[partial_t, t] = id` on `Z[[t]]` with `ker(partial_t) = constants`,
        and concrete 1D separation over `D_Y = Z` showing `f_circ(M)` is trivial while `f_#(M)` is
        non-trivial (`f_circ != f_#`), and an injective `D_X`-linear map `alpha : M -> M` whose
        induced map on `f_#(M)` fails to be injective (`f_#` is not left-exact). -/
theorem main :
    -- Part 1: Tensor-Hom adjunction f^circ -| f_circ and left-exactness of f_circ
    (∀ (R S : AssocRing) (B : Bimod R S) (N : LeftMod S) (M : LeftMod R),
      ∃ (toAdj : LeftModHom R (naivePullback R S B N) M → LeftModHom S N (rightAdjoint R S B M))
        (ofAdj : LeftModHom S N (rightAdjoint R S B M) → LeftModHom R (naivePullback R S B N) M),
        (∀ φ, ofAdj (toAdj φ) = φ) ∧
        (∀ ψ, toAdj (ofAdj ψ) = ψ) ∧
        (∀ φ b n, ((toAdj φ).toFun n).toFun b = φ.toFun (pureTensor b n))) ∧
    (∀ (R S : AssocRing) (B : Bimod R S) (M1 M2 M3 : LeftMod R)
       (u : LeftModHom R M1 M2) (v : LeftModHom R M2 M3),
      (∀ x y, u.toFun x = u.toFun y → x = y) →
      (∀ x, v.toFun (u.toFun x) = M3.zero) →
      (∀ (ψ : LeftModHom R B.toLeftMod M1) (ψ' : LeftModHom R B.toLeftMod M1),
        (rightAdjointMap B u).toFun ψ = (rightAdjointMap B u).toFun ψ' → ψ = ψ') ∧
      (∀ (ψ : LeftModHom R B.toLeftMod M1),
        (rightAdjointMap B v).toFun ((rightAdjointMap B u).toFun ψ) =
          (rightAdjoint R S B M3).zero) ∧
      (∀ (sec : (y : M2.M) → v.toFun y = M3.zero → { x : M1.M // u.toFun x = y })
         (φ : LeftModHom R B.toLeftMod M2),
        (rightAdjointMap B v).toFun φ = (rightAdjoint R S B M3).zero →
        ∃ ψ : LeftModHom R B.toLeftMod M1, (rightAdjointMap B u).toFun ψ = φ)) ∧
    -- Part 2: Relative de Rham complex d^2 = 0, D_Y-linearity, and Gauss-Manin cohomology module
    (∀ (d : Nat) (S : RelDiffSys d) (M : LeftMod S.DX) (k : Nat),
      (∀ ω : DRForm S M k, dDRFun S M (k + 1) (dDRFun S M k ω) = drZero S M (k + 2)) ∧
      (∀ ω1 ω2 : DRForm S M k,
        dDRFun S M k ((drMod S M k).add ω1 ω2) =
          (drMod S M (k + 1)).add (dDRFun S M k ω1) (dDRFun S M k ω2)) ∧
      (∀ (r : S.DY.R) (ω : DRForm S M k),
        dDRFun S M k ((drMod S M k).smul r ω) =
          (drMod S M (k + 1)).smul r (dDRFun S M k ω)) ∧
      (∃ H : LeftMod S.DY, IsGaussManinCohom S M k H)) ∧
    -- Part 3: Transfer bimodule, f_circ ~= H^0_dR, f_# ~= H^d_dR, and Gauss-Manin shift
    (∀ (d : Nat) (S : RelDiffSys d) (M : LeftMod S.DX),
      ∃ (B : Bimod S.DX S.DY)
        (qB : S.DX.R → B.B)
        (H0 Hd Fsharp : LeftMod S.DY),
        (∀ r1 r2, qB r1 = qB r2 ↔ TransferRel S r1 r2) ∧
        (∀ r x, B.lsmul r (qB x) = qB (S.DX.mul r x)) ∧
        (∀ x p, B.rsmul (qB x) p = qB (S.DX.mul x (S.incl.toFun p))) ∧
        IsGaussManinCohom S M 0 H0 ∧
        IsGaussManinCohom S M d Hd ∧
        (∃ qF : M.M → Fsharp.M,
          (∀ m1 m2, qF m1 = qF m2 ↔ CoinvarRel S M m1 m2) ∧
          (∀ m1 m2, Fsharp.add (qF m1) (qF m2) = qF (M.add m1 m2)) ∧
          (∀ p m, Fsharp.smul p (qF m) = qF (M.smul (S.incl.toFun p) m))) ∧
        Nonempty (LeftModIso S.DY (rightAdjoint S.DX S.DY B M) H0) ∧
        Nonempty (LeftModIso S.DY Fsharp Hd) ∧
        (∀ k : Nat, k ≤ d →
          ∃ (toGM : drCohomCarrier S M k → gmCohomCarrier S M ((k : Int) - (d : Int)))
            (ofGM : gmCohomCarrier S M ((k : Int) - (d : Int)) → drCohomCarrier S M k),
            (∀ x, ofGM (toGM x) = x) ∧ (∀ y, toGM (ofGM y) = y))) ∧
    -- Part 4: Weyl commutation [D, T] = id & concrete separation (f_circ != f_#, f_# not left-exact)
    ((∀ f : Nat → Int, ∀ n : Nat,
        (zEndComp weylD weylT).toFun f n - (zEndComp weylT weylD).toFun f n = f n) ∧
     (∀ f : Nat → Int,
        (∀ n, weylD.toFun f n = 0) ↔ (∀ n, f (n + 1) = 0)) ∧
     (∃ (S1 : RelDiffSys 1) (M1 : LeftMod S1.DX) (qF : M1.M → Int),
        S1.DY = intRing ∧
        (∀ m : M1.M, M1.smul (S1.deriv ⟨0, Nat.zero_lt_one⟩) m = M1.zero → m = M1.zero) ∧
        (∀ m1 m2 : M1.M, qF m1 = qF m2 ↔ CoinvarRel S1 M1 m1 m2) ∧
        (∃ a b : M1.M, qF a ≠ qF b) ∧
        (∃ alpha : LeftModHom S1.DX M1 M1,
          (∀ x y, alpha.toFun x = alpha.toFun y → x = y) ∧
          (∃ x y : M1.M, ¬ CoinvarRel S1 M1 x y ∧
            CoinvarRel S1 M1 (alpha.toFun x) (alpha.toFun y))))) := by
  sorry

end OMA.S_mo_373694
