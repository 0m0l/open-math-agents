import Mathlib.Logic.Equiv.Defs

/-!
# MathOverflow 331927: Translation Functor on Parabolic Verma Modules

Formalization of the key algebraic step establishing
$T_\nu^\eta(M_I(x \cdot \nu)) \cong M_I(x \cdot \eta)$ in BGG Category $\mathcal{O}$:
given the right-exact presentations (Humphreys Theorem 9.4)
$$
  \bigoplus_{\alpha \in I} M(s_\alpha x \cdot \eta) \xrightarrow{\;\widetilde{f}\;} M(x \cdot \eta)
  \xrightarrow{\;\widetilde{g}\;} T_\nu^\eta(M_I(x \cdot \nu)) \to 0
$$
and
$$
  \bigoplus_{\alpha \in I} M(s_\alpha x \cdot \eta) \xrightarrow{\;f'\;} M(x \cdot \eta)
  \xrightarrow{\;g'\;} M_I(x \cdot \eta) \to 0,
$$
where $\widetilde{f} = T_\nu^\eta(f)$ (transported along $T_\nu^\eta(M(w\cdot\nu)) \cong M(w\cdot\eta)$):

1. **Preservation of Non-Zero Components under Equivalence**:
   Conjugating any non-zero linear morphism $f_\alpha : A_\alpha \to B$ by linear isomorphisms
   $\phi_\alpha : A_\alpha \xrightarrow{\sim} A'_\alpha$ and $\psi : B \xrightarrow{\sim} B'$
   yields a non-zero morphism $\psi \circ f_\alpha \circ \phi_\alpha^{-1}$.

2. **One-Dimensional Hom Scaling & Image Equality $\mathrm{Im}(\widetilde{f}) = \mathrm{Im}(f')$**:
   For any finite index set `Fin r`, vector spaces $A_\alpha, B$ over a field $k$, and linear
   components $f'_\alpha, \widetilde{f}_\alpha : A_\alpha \to B$: if each $\widetilde{f}_\alpha$
   is non-zero and lies in the 1-dimensional Hom space spanned by $f'_\alpha$ (as holds because
   $\dim \mathrm{Hom}_{\mathcal{O}}(M(s_\alpha x\cdot\eta), M(x\cdot\eta)) \le 1$ and $f'_\alpha \neq 0$),
   then each scaling factor $c_\alpha$ is non-zero, $\widetilde{f}$ and $f'$ factor through each
   other via an explicit diagonal automorphism $D_c$ of $\bigoplus_{\alpha} A_\alpha$, and
   $\mathrm{Im}(\widetilde{f}) = \mathrm{Im}(f')$ (without requiring the sum of images to be direct).

3. **Cokernel Isomorphism $T_\nu^\eta(M_I(x \cdot \nu)) \cong M_I(x \cdot \eta)$**:
   Both the explicit quotient cokernels $B / \mathrm{Im}(\widetilde{f}) \simeq B / \mathrm{Im}(f')$
   and any two universal cokernels $(Q_1, g_1)$ of $\widetilde{f}$ and $(Q_2, g_2)$ of $f'$ are
   canonically linearly isomorphic via an isomorphism intertwining $g_1$ and $g_2$.

4. **Concrete $\mathbb{F}_5$ Positive & Negative Witnesses**:
   - *(Positive)* $|I| = 2$ with non-trivial overlapping images in $\mathbb{F}_5^3$ and non-unit
     invertible scalars $c_0 = 2, c_1 = 3$: $\widetilde{f} \neq f'$, images overlap non-trivially,
     yet $\mathrm{Im}(\widetilde{f}) = \mathrm{Im}(f')$.
   - *(Negative 1: vanishing scalar $c_1 = 0$)*: each component is a scalar multiple of $f'_\alpha$,
     yet $c_1 = 0$ breaks $\mathrm{Im}(\widetilde{f}) = \mathrm{Im}(f')$.
   - *(Negative 2: $\dim \mathrm{Hom} > 1$)*: both $f'$ and $\widetilde{f}$ are injective (hence
     non-zero), yet no scalar $c$ satisfies $\widetilde{f} = c \cdot f'$ and
     $\mathrm{Im}(\widetilde{f}) \neq \mathrm{Im}(f')$.
-/

namespace OMA.S_mo_331927

/-- Minimal field structure. -/
structure KField where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  zero_ne_one : zero ≠ one
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one

/-- Minimal vector space over `k`. -/
structure KVec (k : KField) where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : k.Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  one_smul : ∀ a, smul k.one a = a
  mul_smul : ∀ r s a, smul (k.mul r s) a = smul r (smul s a)
  smul_add : ∀ r a b, smul r (add a b) = add (smul r a) (smul r b)
  add_smul : ∀ r s a, smul (k.add r s) a = add (smul r a) (smul s a)

/-- Linear map between `k`-vector spaces. -/
structure KLin {k : KField} (V W : KVec k) where
  toFun : V.Carrier → W.Carrier
  map_zero : toFun V.zero = W.zero
  map_add : ∀ u v, toFun (V.add u v) = W.add (toFun u) (toFun v)
  map_smul : ∀ r v, toFun (V.smul r v) = W.smul r (toFun v)

/-- Linear isomorphism between `k`-vector spaces. -/
structure KLinIso {k : KField} (V W : KVec k) where
  toLin : KLin V W
  invLin : KLin W V
  left_inv : ∀ v, invLin.toFun (toLin.toFun v) = v
  right_inv : ∀ w, toLin.toFun (invLin.toFun w) = w

/-- Finite direct sum $\bigoplus_{i : \mathrm{Fin}\, r} A_i$ as a `k`-vector space. -/
def finDirectSum {k : KField} {r : Nat} (A : Fin r → KVec k) : KVec k where
  Carrier := (i : Fin r) → (A i).Carrier
  zero := fun i => (A i).zero
  add := fun x y i => (A i).add (x i) (y i)
  neg := fun x i => (A i).neg (x i)
  smul := fun c x i => (A i).smul c (x i)
  add_assoc := fun x y z => funext fun i => (A i).add_assoc (x i) (y i) (z i)
  add_comm := fun x y => funext fun i => (A i).add_comm (x i) (y i)
  zero_add := fun x => funext fun i => (A i).zero_add (x i)
  add_zero := fun x => funext fun i => (A i).add_zero (x i)
  add_left_neg := fun x => funext fun i => (A i).add_left_neg (x i)
  one_smul := fun x => funext fun i => (A i).one_smul (x i)
  mul_smul := fun c d x => funext fun i => (A i).mul_smul c d (x i)
  smul_add := fun c x y => funext fun i => (A i).smul_add c (x i) (y i)
  add_smul := fun c d x => funext fun i => (A i).add_smul c d (x i)

/-- Finite sum of a `Fin r`-indexed family in a `k`-vector space `B`. -/
def finSum {k : KField} (B : KVec k) : {r : Nat} → (Fin r → B.Carrier) → B.Carrier
  | 0, _ => B.zero
  | _ + 1, f => B.add (f ⟨0, Nat.zero_lt_succ _⟩) (finSum B (fun i => f i.succ))

/-- Induced sum map $\sum_{i : \mathrm{Fin}\, r} f_i : \bigoplus_i A_i \to B$. -/
def sumMapFun {k : KField} {r : Nat} {A : Fin r → KVec k} {B : KVec k}
    (f : (i : Fin r) → KLin (A i) B) (x : (finDirectSum A).Carrier) : B.Carrier :=
  finSum B (fun i => (f i).toFun (x i))

/-- Image predicate $\mathrm{Im}(F) \subseteq B$ of a map $F : X \to B$. -/
def InImage {X B : Type} (F : X → B) (b : B) : Prop :=
  ∃ x : X, F x = b

/-- Quotient equivalence relation $b_1 - b_2 \in \mathrm{Im}(F)$ for `Coker F`. -/
def CokerRel {k : KField} {X : Type} {B : KVec k} (F : X → B.Carrier)
    (b1 b2 : B.Carrier) : Prop :=
  InImage F (B.add b1 (B.neg b2))

/-- Explicit quotient cokernel $B / \mathrm{Im}(F)$. -/
abbrev Coker {k : KField} {X : Type} {B : KVec k} (F : X → B.Carrier) : Type :=
  Quot (CokerRel F)

/-- Universal cokernel data for a map $F : X \to B$ (modeling right-exact sequences
    $X \xrightarrow{F} B \xrightarrow{g} Q \to 0$). -/
structure UnivCoker {k : KField} {X : Type} {B : KVec k} (F : X → B.Carrier) (Q : KVec k) where
  proj : KLin B Q
  comp_zero : ∀ x, proj.toFun (F x) = Q.zero
  desc : ∀ (Z : KVec k) (h : KLin B Z), (∀ x, h.toFun (F x) = Z.zero) → KLin Q Z
  desc_comp : ∀ (Z : KVec k) (h : KLin B Z) (hz : ∀ x, h.toFun (F x) = Z.zero) (b : B.Carrier),
    (desc Z h hz).toFun (proj.toFun b) = h.toFun b
  uniq : ∀ (Z : KVec k) (u v : KLin Q Z),
    (∀ b, u.toFun (proj.toFun b) = v.toFun (proj.toFun b)) →
    ∀ q, u.toFun q = v.toFun q

/-- Non-zero morphism predicate: $\exists a,\; f(a) \neq 0$. -/
def IsNonZeroLin {k : KField} {A B : KVec k} (f : KLin A B) : Prop :=
  ∃ a : A.Carrier, f.toFun a ≠ B.zero

/-- Scalar proportionality: $g = c \cdot f$ pointwise. -/
def IsScalarMulLin {k : KField} {A B : KVec k} (c : k.Carrier) (f g : KLin A B) : Prop :=
  ∀ a : A.Carrier, g.toFun a = B.smul c (f.toFun a)

/--
Main theorem for MathOverflow 331927 (Translation functor on parabolic Verma modules):

1. **Equivalence Preservation of Non-Zero Components**:
   If $f : A \to B$ is non-zero and $\phi : A \xrightarrow{\sim} A'$,
   $\psi : B \xrightarrow{\sim} B'$ are linear isomorphisms, then
   $\psi \circ f \circ \phi^{-1}$ is non-zero.

2. **One-Dimensional Hom Scaling, Diagonal Factorization & Image Equality**:
   For any `KField k`, finite index `Fin r`, vector spaces $A_i, B$, and linear components
   $f'_i, \widetilde{f}_i : A_i \to B$: if each $\widetilde{f}_i$ is non-zero and is a scalar
   multiple of $f'_i$ ($\exists c_i,\; \widetilde{f}_i = c_i \cdot f'_i$), then every $c_i \neq 0$,
   there is a diagonal automorphism $D$ of $\bigoplus_i A_i$ with
   $\mathrm{sumMap}(\widetilde{f}) = \mathrm{sumMap}(f') \circ D$, and
   $\mathrm{Im}(\mathrm{sumMap}(\widetilde{f})) = \mathrm{Im}(\mathrm{sumMap}(f'))$.

3. **Cokernel Isomorphism $T_\nu^\eta(M_I(x\cdot\nu)) \cong M_I(x\cdot\eta)$**:
   Under the same hypotheses:
   - Explicit quotient cokernels are equivalent: `Coker (sumMapFun fT) ≃ Coker (sumMapFun f')`;
   - Any universal cokernels $(Q_1, g_1)$ of $\mathrm{sumMap}(\widetilde{f})$ and $(Q_2, g_2)$
     of $\mathrm{sumMap}(f')$ admit an explicit linear isomorphism `u : KLinIso Q1 Q2`
     intertwining the projections (`u.toLin ∘ g1 = g2` and `u.invLin ∘ g2 = g1`).

4. **Concrete $\mathbb{F}_5$ Positive & Negative Witnesses**:
   - *(Positive)* Overlapping 2-component witness in $\mathbb{F}_5^3$ with invertible non-unit
     scalars $c_0 = 2, c_1 = 3$: $\widetilde{f} \neq f'$, $\mathrm{Im}(f'_0) \cap \mathrm{Im}(f'_1) \neq \{0\}$,
     yet $\mathrm{Im}(\mathrm{sumMap}(\widetilde{f})) = \mathrm{Im}(\mathrm{sumMap}(f'))$.
   - *(Negative 1: $c_1 = 0$)*: componentwise scalar multiple with $c_1 = 0$ violates image equality.
   - *(Negative 2: $\dim \mathrm{Hom} > 1$)*: two injective (hence non-zero) linear maps
     $\mathbb{F}_5 \to \mathbb{F}_5^2$ are not scalar multiples and have distinct images.
-/
theorem main :
    (∀ (k : KField) (A A' B B' : KVec k)
        (phi : KLinIso A A') (psi : KLinIso B B') (f : KLin A B),
      IsNonZeroLin f →
      ∃ a' : A'.Carrier, psi.toLin.toFun (f.toFun (phi.invLin.toFun a')) ≠ B'.zero) ∧
    (∀ (k : KField) (r : Nat) (A : Fin r → KVec k) (B : KVec k)
        (f' fT : (i : Fin r) → KLin (A i) B)
        (c : Fin r → k.Carrier),
      (∀ i, IsNonZeroLin (fT i)) →
      (∀ i, IsScalarMulLin (c i) (f' i) (fT i)) →
      (∀ i, c i ≠ k.zero) ∧
      (∃ D : KLinIso (finDirectSum A) (finDirectSum A),
        (∀ x, sumMapFun fT x = sumMapFun f' (D.toLin.toFun x)) ∧
        (∀ x, sumMapFun f' x = sumMapFun fT (D.invLin.toFun x))) ∧
      (∀ b, InImage (sumMapFun fT) b ↔ InImage (sumMapFun f') b)) ∧
    (∀ (k : KField) (r : Nat) (A : Fin r → KVec k) (B : KVec k)
        (f' fT : (i : Fin r) → KLin (A i) B)
        (c : Fin r → k.Carrier),
      (∀ i, IsNonZeroLin (fT i)) →
      (∀ i, IsScalarMulLin (c i) (f' i) (fT i)) →
      Nonempty (Coker (sumMapFun fT) ≃ Coker (sumMapFun f')) ∧
      (∀ (Q1 Q2 : KVec k)
          (C1 : UnivCoker (sumMapFun fT) Q1)
          (C2 : UnivCoker (sumMapFun f') Q2),
        ∃ u : KLinIso Q1 Q2,
          (∀ b, u.toLin.toFun (C1.proj.toFun b) = C2.proj.toFun b) ∧
          (∀ b, u.invLin.toFun (C2.proj.toFun b) = C1.proj.toFun b))) ∧
    ((∃ (k : KField) (A : Fin 2 → KVec k) (B : KVec k)
        (f' fT : (i : Fin 2) → KLin (A i) B) (c : Fin 2 → k.Carrier)
        (bOverlap : B.Carrier),
        (∀ i, IsNonZeroLin (fT i)) ∧
        (∀ i, IsScalarMulLin (c i) (f' i) (fT i)) ∧
        (∃ x, sumMapFun fT x ≠ sumMapFun f' x) ∧
        bOverlap ≠ B.zero ∧
        InImage (f' ⟨0, Nat.zero_lt_two⟩).toFun bOverlap ∧
        InImage (f' ⟨1, Nat.lt_succ_self 1⟩).toFun bOverlap ∧
        (∀ b, InImage (sumMapFun fT) b ↔ InImage (sumMapFun f') b)) ∧
     (∃ (k : KField) (A : Fin 2 → KVec k) (B : KVec k)
        (f' fT : (i : Fin 2) → KLin (A i) B) (c : Fin 2 → k.Carrier)
        (bMiss : B.Carrier),
        (∀ i, IsScalarMulLin (c i) (f' i) (fT i)) ∧
        c ⟨1, Nat.lt_succ_self 1⟩ = k.zero ∧
        InImage (sumMapFun f') bMiss ∧
        ¬ InImage (sumMapFun fT) bMiss) ∧
     (∃ (k : KField) (A B : KVec k) (f' fT : KLin A B) (bMiss : B.Carrier),
        (∀ a1 a2, f'.toFun a1 = f'.toFun a2 → a1 = a2) ∧
        (∀ a1 a2, fT.toFun a1 = fT.toFun a2 → a1 = a2) ∧
        IsNonZeroLin f' ∧
        IsNonZeroLin fT ∧
        (∀ c : k.Carrier, ¬ IsScalarMulLin c f' fT) ∧
        InImage fT.toFun bMiss ∧
        ¬ InImage f'.toFun bMiss)) := by
  sorry

end OMA.S_mo_331927
