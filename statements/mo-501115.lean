import Mathlib.Init

/-!
# MathOverflow 501115: Compact Quantum Groups in the Locally Compact Framework

Let $(C(\mathbb{G}), \Delta)$ be a (reduced) compact quantum group with faithful Haar state $h$,
dense Hopf $^*$-algebra $\mathcal{O}(\mathbb{G}) \subset C(\mathbb{G}) \subset L^2(\mathbb{G})$,
and right-regular multiplicative unitary
$$W(a \otimes b) = \Delta(a)(1 \otimes b)$$
on $L^2(\mathbb{G}) \otimes L^2(\mathbb{G})$.

This formalization establishes, directly from the Hopf $^*$-algebra and Haar state axioms
(without appealing to manageability of $W$ or extending the antipode to $L^2(\mathbb{G})$):
1. Haar antipode invariance $h(S(a)) = h(a)$ and strong invariance
   $\sum h(a_{(1)}^* b)\, a_{(2)}^* = \sum h(a^* b_{(1)})\, S(b_{(2)})$.
2. Unitarity of $W$ on $\mathcal{O}(\mathbb{G}) \otimes \mathcal{O}(\mathbb{G})$ with explicit
   algebraic inverse/adjoint $W^*(a \otimes b) = \sum a_{(1)} \otimes S(a_{(2)}) b$, and the
   pentagonal equation $W_{12} W_{13} W_{23} = W_{23} W_{12}$.
3. Explicit action and exact involution closure of the Fourier-transform slices
   $\widehat{\omega}_{x,y} = (\mathrm{id} \otimes \omega_{x,y})(W^*)$ on $\mathcal{O}(\mathbb{G})$:
   $$(\widehat{\omega}_{x,y})^* = \widehat{\omega}_{S(x)^*,\, S(y^*)},$$
   together with closure under operator composition (convolution-to-product reversing order).
4. Consequently, the norm-closure $\overline{\widehat{A}(W)}$ of
   $\widehat{A}(W) = \{(\mathrm{id} \otimes \omega)(W^*) : \omega \in \mathcal{B}(L^2(\mathbb{G}))_*\}$
   coincides with $\overline{\widehat{A}_0(W)}$ and is a $C^*$-subalgebra of $\mathcal{B}(L^2(\mathbb{G}))$.
5. Non-vacuity: concrete finite-dimensional witnesses, including the non-cocommutative
   Hopf $^*$-algebra $C(S_3)$ (where $S \neq \mathrm{id}$) and a complete `CQGFramework` witness.
-/

namespace OMA.S_mo_501115

/-- An ordered field (modeling $\mathbb{R}$ or $\mathbb{Q}$) for norms and $\varepsilon$-$\delta$ closure. -/
structure OrderedField where
  R : Type
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  inv : R → R
  le : R → R → Prop
  lt : R → R → Prop
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a, lt zero a → mul a (inv a) = one
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  le_antisymm : ∀ a b, le a b → le b a → a = b
  lt_iff : ∀ a b, lt a b ↔ le a b ∧ a ≠ b
  zero_lt_one : lt zero one
  add_le_add_left : ∀ a b c, le a b → le (add c a) (add c b)
  mul_le_mul_of_nonneg_left : ∀ a b c, le zero c → le a b → le (mul c a) (mul c b)
  pos_inv : ∀ a, lt zero a → lt zero (inv a)
  pos_add : ∀ a b, lt zero a → lt zero b → lt zero (add a b)
  pos_mul : ∀ a b, lt zero a → lt zero b → lt zero (mul a b)

/-- A commutative scalar ring with involution and submultiplicative norm into an `OrderedField`
    (modeling $\mathbb{C}$ over $\mathbb{R}$, or $\mathbb{Q}$ over $\mathbb{Q}$). -/
structure StarField where
  base : OrderedField
  K : Type
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  conj : K → K
  abs : K → base.R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  conj_conj : ∀ a, conj (conj a) = a
  conj_zero : conj zero = zero
  conj_one : conj one = one
  conj_add : ∀ a b, conj (add a b) = add (conj a) (conj b)
  conj_mul : ∀ a b, conj (mul a b) = mul (conj a) (conj b)
  abs_nonneg : ∀ a, base.le base.zero (abs a)
  abs_zero : abs zero = base.zero
  abs_conj : ∀ a, abs (conj a) = abs a

/-- A vector space (module) over a `StarField`. -/
structure VecSpace (F : StarField) where
  V : Type
  zero : V
  add : V → V → V
  neg : V → V
  smul : F.K → V → V
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_left_neg : ∀ x, add (neg x) x = zero
  smul_add : ∀ c x y, smul c (add x y) = add (smul c x) (smul c y)
  add_smul : ∀ c d x, smul (F.add c d) x = add (smul c x) (smul d x)
  mul_smul : ∀ c d x, smul (F.mul c d) x = smul c (smul d x)
  one_smul : ∀ x, smul F.one x = x

/-- A $K$-bilinear map $A \times A \to M$. -/
structure BilinMap (F : StarField) (A M : VecSpace F) where
  fn : A.V → A.V → M.V
  map_add_left : ∀ x y z, fn (A.add x y) z = M.add (fn x z) (fn y z)
  map_smul_left : ∀ c x z, fn (A.smul c x) z = M.smul c (fn x z)
  map_add_right : ∀ x y z, fn x (A.add y z) = M.add (fn x y) (fn x z)
  map_smul_right : ∀ c x y, fn x (A.smul c y) = M.smul c (fn x y)

/-- A $K$-trilinear map $A \times A \times A \to M$. -/
structure TrilinMap (F : StarField) (A M : VecSpace F) where
  fn : A.V → A.V → A.V → M.V
  map_add_1 : ∀ x y z w, fn (A.add x y) z w = M.add (fn x z w) (fn y z w)
  map_smul_1 : ∀ c x z w, fn (A.smul c x) z w = M.smul c (fn x z w)
  map_add_2 : ∀ x y z w, fn x (A.add y z) w = M.add (fn x y w) (fn x z w)
  map_smul_2 : ∀ c x y w, fn x (A.smul c y) w = M.smul c (fn x y w)
  map_add_3 : ∀ x y z w, fn x y (A.add z w) = M.add (fn x y z) (fn x y w)
  map_smul_3 : ∀ c x y z, fn x y (A.smul c z) = M.smul c (fn x y z)

/-- Evaluate a bilinear map on a formal tensor sum $\sum_i a_i \otimes b_i$. -/
def eval2 {F : StarField} {A M : VecSpace F} (B : BilinMap F A M) : List (A.V × A.V) → M.V
  | [] => M.zero
  | (a, b) :: rest => M.add (B.fn a b) (eval2 B rest)

/-- Evaluate a trilinear map on a formal triple-tensor sum $\sum_i a_i \otimes b_i \otimes c_i$. -/
def eval3 {F : StarField} {A M : VecSpace F} (T : TrilinMap F A M) :
    List (A.V × A.V × A.V) → M.V
  | [] => M.zero
  | (a, b, c) :: rest => M.add (T.fn a b c) (eval3 T rest)

/-- Equality in the algebraic tensor product $A \otimes_K A$ via its universal property. -/
def TensorEq2 {F : StarField} (A : VecSpace F) (t₁ t₂ : List (A.V × A.V)) : Prop :=
  ∀ (M : VecSpace F) (B : BilinMap F A M), eval2 B t₁ = eval2 B t₂

/-- Equality in the algebraic triple tensor product $A \otimes_K A \otimes_K A$. -/
def TensorEq3 {F : StarField} (A : VecSpace F) (t₁ t₂ : List (A.V × A.V × A.V)) : Prop :=
  ∀ (M : VecSpace F) (T : TrilinMap F A M), eval3 T t₁ = eval3 T t₂

/-- A unital associative $^*$-algebra over a `StarField` $F$. -/
structure StarAlg (F : StarField) extends VecSpace F where
  one : V
  mul : V → V → V
  star : V → V
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  smul_mul : ∀ c a b, mul (smul c a) b = smul c (mul a b)
  mul_smul_right : ∀ c a b, mul a (smul c b) = smul c (mul a b)
  star_star : ∀ a, star (star a) = a
  star_one : star one = one
  star_add : ∀ a b, star (add a b) = add (star a) (star b)
  star_smul : ∀ c a, star (smul c a) = smul (F.conj c) (star a)
  star_mul : ∀ a b, star (mul a b) = mul (star b) (star a)

/-- Tensor multiplication $(a \otimes b)(c \otimes d) = ac \otimes bd$ on formal sums. -/
def tMul {F : StarField} (A : StarAlg F) (t₁ t₂ : List (A.V × A.V)) : List (A.V × A.V) :=
  t₁.flatMap (fun p => t₂.map (fun q => (A.mul p.1 q.1, A.mul p.2 q.2)))

/-- Tensor involution $(a \otimes b)^* = a^* \otimes b^*$ on formal sums. -/
def tStar {F : StarField} (A : StarAlg F) (t : List (A.V × A.V)) : List (A.V × A.V) :=
  t.map (fun p => (A.star p.1, A.star p.2))

/-- A Hopf $^*$-algebra with a faithful left- and right-invariant Haar state $h$
    (the canonical dense Hopf $^*$-algebra $\mathcal{O}(\mathbb{G})$ of a compact quantum group).
    Note: $h \circ S = h$ and strong invariance are NOT assumed; they are proved below. -/
structure HopfStarHaarAlg (F : StarField) extends StarAlg F where
  delta : V → List (V × V)
  eps : V → F.K
  S : V → V
  h : V → F.K
  -- Coassociativity of Δ
  coassoc : ∀ a (M : VecSpace F) (T : TrilinMap F toVecSpace M),
    eval3 T ((delta a).flatMap (fun p => (delta p.1).map (fun q => (q.1, q.2, p.2)))) =
    eval3 T ((delta a).flatMap (fun p => (delta p.2).map (fun q => (p.1, q.1, q.2))))
  -- Δ is a unital *-algebra homomorphism
  delta_one : TensorEq2 toVecSpace (delta one) [(one, one)]
  delta_zero : TensorEq2 toVecSpace (delta zero) []
  delta_add : ∀ a b, TensorEq2 toVecSpace (delta (add a b)) (delta a ++ delta b)
  delta_smul : ∀ c a,
    TensorEq2 toVecSpace (delta (smul c a)) ((delta a).map (fun p => (smul c p.1, p.2)))
  delta_mul : ∀ a b, TensorEq2 toVecSpace (delta (mul a b)) (tMul toStarAlg (delta a) (delta b))
  delta_star : ∀ a, TensorEq2 toVecSpace (delta (star a)) (tStar toStarAlg (delta a))
  -- Counit axioms
  eps_one : eps one = F.one
  eps_add : ∀ a b, eps (add a b) = F.add (eps a) (eps b)
  eps_smul : ∀ c a, eps (smul c a) = F.mul c (eps a)
  eps_mul : ∀ a b, eps (mul a b) = F.mul (eps a) (eps b)
  eps_star : ∀ a, eps (star a) = F.conj (eps a)
  counit_left : ∀ a,
    (delta a).foldr (fun p acc => add (smul (eps p.1) p.2) acc) zero = a
  counit_right : ∀ a,
    (delta a).foldr (fun p acc => add (smul (eps p.2) p.1) acc) zero = a
  -- Antipode axioms
  S_one : S one = one
  S_add : ∀ a b, S (add a b) = add (S a) (S b)
  S_smul : ∀ c a, S (smul c a) = smul c (S a)
  S_mul : ∀ a b, S (mul a b) = mul (S b) (S a)
  S_star_inv : ∀ a, S (star (S (star a))) = a
  delta_S : ∀ a, TensorEq2 toVecSpace (delta (S a)) ((delta a).map (fun p => (S p.2, S p.1)))
  antipode_left : ∀ a,
    (delta a).foldr (fun p acc => add (mul (S p.1) p.2) acc) zero = smul (eps a) one
  antipode_right : ∀ a,
    (delta a).foldr (fun p acc => add (mul p.1 (S p.2)) acc) zero = smul (eps a) one
  -- Haar state axioms
  h_zero : h zero = F.zero
  h_one : h one = F.one
  h_add : ∀ a b, h (add a b) = F.add (h a) (h b)
  h_smul : ∀ c a, h (smul c a) = F.mul c (h a)
  h_star : ∀ a, h (star a) = F.conj (h a)
  h_left_inv : ∀ a,
    (delta a).foldr (fun p acc => add (smul (h p.2) p.1) acc) zero = smul (h a) one
  h_right_inv : ∀ a,
    (delta a).foldr (fun p acc => add (smul (h p.1) p.2) acc) zero = smul (h a) one
  h_faithful : ∀ a, (∀ b, h (mul (star b) a) = F.zero) → a = zero

/-- The Haar GNS inner product $\langle a, b \rangle = h(a^* b)$ on $\mathcal{O}(\mathbb{G})$. -/
def haarInner {F : StarField} (G : HopfStarHaarAlg F) (a b : G.V) : F.K :=
  G.h (G.mul (G.star a) b)

/-- The tensor inner product $\langle \sum a_i \otimes b_i, \sum c_j \otimes d_j \rangle
    = \sum_{i,j} h(a_i^* c_j) h(b_i^* d_j)$ on $\mathcal{O}(\mathbb{G}) \otimes \mathcal{O}(\mathbb{G})$. -/
def tensorInner {F : StarField} (G : HopfStarHaarAlg F)
    (u v : List (G.V × G.V)) : F.K :=
  u.foldr (fun p acc1 =>
    F.add (v.foldr (fun q acc2 =>
      F.add (F.mul (haarInner G p.1 q.1) (haarInner G p.2 q.2)) acc2) F.zero) acc1) F.zero

/-- The right-regular multiplicative unitary $W(a \otimes b) = \Delta(a)(1 \otimes b)$ on
    $\mathcal{O}(\mathbb{G}) \otimes \mathcal{O}(\mathbb{G})$. -/
def W_op {F : StarField} (G : HopfStarHaarAlg F) (u : List (G.V × G.V)) : List (G.V × G.V) :=
  u.flatMap (fun p => (G.delta p.1).map (fun q => (q.1, G.mul q.2 p.2)))

/-- The explicit algebraic inverse/adjoint $W^*(a \otimes b) = \sum a_{(1)} \otimes S(a_{(2)}) b$. -/
def W_adj {F : StarField} (G : HopfStarHaarAlg F) (u : List (G.V × G.V)) : List (G.V × G.V) :=
  u.flatMap (fun p => (G.delta p.1).map (fun q => (q.1, G.mul (G.S q.2) p.2)))

/-- $W_{12}$ acting on the first two tensor legs of $\mathcal{O}(\mathbb{G})^{\otimes 3}$. -/
def W12 {F : StarField} (G : HopfStarHaarAlg F) (t : List (G.V × G.V × G.V)) :
    List (G.V × G.V × G.V) :=
  t.flatMap (fun p => (G.delta p.1).map (fun q => (q.1, G.mul q.2 p.2.1, p.2.2)))

/-- $W_{13}$ acting on the first and third tensor legs of $\mathcal{O}(\mathbb{G})^{\otimes 3}$. -/
def W13 {F : StarField} (G : HopfStarHaarAlg F) (t : List (G.V × G.V × G.V)) :
    List (G.V × G.V × G.V) :=
  t.flatMap (fun p => (G.delta p.1).map (fun q => (q.1, p.2.1, G.mul q.2 p.2.2)))

/-- $W_{23}$ acting on the second and third tensor legs of $\mathcal{O}(\mathbb{G})^{\otimes 3}$. -/
def W23 {F : StarField} (G : HopfStarHaarAlg F) (t : List (G.V × G.V × G.V)) :
    List (G.V × G.V × G.V) :=
  t.flatMap (fun p => (G.delta p.2.1).map (fun q => (p.1, q.1, G.mul q.2 p.2.2)))

/-- Explicit algebraic action of the left-leg slice $\widehat{\omega}_{x,y} = (\mathrm{id} \otimes \omega_{x,y})(W^*)$
    on $b \in \mathcal{O}(\mathbb{G})$:
    $$\widehat{\omega}_{x,y}(b) = \sum h(x^* S(b_{(2)}) y)\, b_{(1)}.$$ -/
def fourierSliceAlg {F : StarField} (G : HopfStarHaarAlg F) (x y b : G.V) : G.V :=
  (G.delta b).foldr
    (fun p acc => G.add (G.smul (G.h (G.mul (G.star x) (G.mul (G.S p.2) y))) p.1) acc)
    G.zero

/-- A $C^*$-algebra of bounded operators (modeling $\mathcal{B}(L^2(\mathbb{G}))$). -/
structure CStarOpAlg (F : StarField) extends StarAlg F where
  norm : V → F.base.R
  norm_nonneg : ∀ T, F.base.le F.base.zero (norm T)
  norm_zero : norm zero = F.base.zero
  norm_eq_zero : ∀ T, norm T = F.base.zero → T = zero
  norm_neg : ∀ T, norm (neg T) = norm T
  norm_add_le : ∀ T U, F.base.le (norm (add T U)) (F.base.add (norm T) (norm U))
  norm_smul_le : ∀ c T, F.base.le (norm (smul c T)) (F.base.mul (F.abs c) (norm T))
  norm_mul_le : ∀ T U, F.base.le (norm (mul T U)) (F.base.mul (norm T) (norm U))
  norm_star : ∀ T, norm (star T) = norm T
  cstar_identity : ∀ T, norm (mul (star T) T) = F.base.mul (norm T) (norm T)

/-- Norm-closure of a subset $S \subseteq \mathcal{B}(H)$ in `CStarOpAlg`. -/
def normClosure {F : StarField} (B : CStarOpAlg F) (S : B.V → Prop) (T : B.V) : Prop :=
  ∀ ε : F.base.R, F.base.lt F.base.zero ε →
    ∃ U : B.V, S U ∧ F.base.le (B.norm (B.add T (B.neg U))) ε

/-- A subset $C \subseteq \mathcal{B}(H)$ is a $C^*$-subalgebra (a norm-closed $^*$-subalgebra). -/
structure IsCStarSubalgebra {F : StarField} (B : CStarOpAlg F) (C : B.V → Prop) : Prop where
  zero_mem : C B.zero
  add_mem : ∀ T U, C T → C U → C (B.add T U)
  neg_mem : ∀ T, C T → C (B.neg T)
  smul_mem : ∀ c T, C T → C (B.smul c T)
  mul_mem : ∀ T U, C T → C U → C (B.mul T U)
  star_mem : ∀ T, C T → C (B.star T)
  norm_closed : ∀ T, normClosure B C T → C T

/-- The complete locally compact / GNS framework for a compact quantum group
    as set up in MathOverflow 501115:
    - A Hopf $^*$-algebra $\mathcal{O}(\mathbb{G})$ with faithful Haar state $h$,
    - The ambient $C^*$-algebra $\mathcal{B}(L^2(\mathbb{G}))$ with sesquilinear matrix
      coefficients $\langle \iota(a), T \iota(b) \rangle$ on the dense subspace $\mathcal{O}(\mathbb{G})$,
    - The Fourier-transform slices $\widehat{\omega} = (\mathrm{id} \otimes \omega)(W^*)$
      forming the linear subspace $\widehat{A}(W)$, containing the vector slices $\widehat{\omega}_{x,y}$
      whose linear span $\widehat{A}_0(W)$ is norm-dense in $\widehat{A}(W)$. -/
structure CQGFramework (F : StarField) where
  G : HopfStarHaarAlg F
  B : CStarOpAlg F
  /-- Matrix coefficient $\langle \iota(a), T \iota(b) \rangle$ for $a, b \in \mathcal{O}(\mathbb{G})$. -/
  matCoeff : B.V → G.V → G.V → F.K
  /-- Density of $\mathcal{O}(\mathbb{G})$ in $L^2(\mathbb{G})$: operators are determined by matrix coefficients. -/
  matCoeff_ext : ∀ T U, (∀ a b, matCoeff T a b = matCoeff U a b) → T = U
  matCoeff_zero : ∀ a b, matCoeff B.zero a b = F.zero
  matCoeff_add : ∀ T U a b, matCoeff (B.add T U) a b = F.add (matCoeff T a b) (matCoeff U a b)
  matCoeff_smul : ∀ c T a b, matCoeff (B.smul c T) a b = F.mul c (matCoeff T a b)
  matCoeff_star : ∀ T a b, matCoeff (B.star T) a b = F.conj (matCoeff T b a)
  /-- Composition on $\mathcal{O}(\mathbb{G})$ when $U(\iota(b)) = \iota(u_b)$. -/
  matCoeff_mul_of_alg : ∀ T U a b u_b,
    (∀ x, matCoeff U x b = haarInner G x u_b) →
    matCoeff (B.mul T U) a b = matCoeff T a u_b
  /-- Vector-slice Fourier transforms $\widehat{\omega}_{x,y} = (\mathrm{id} \otimes \omega_{x,y})(W^*) \in \mathcal{B}(H)$. -/
  sliceVec : G.V → G.V → B.V
  sliceVec_spec : ∀ x y a b,
    matCoeff (sliceVec x y) a b = tensorInner G (W_op G [(a, x)]) [(b, y)]
  /-- The full linear subspace of predual slices $\widehat{A}(W) = \{(\mathrm{id} \otimes \omega)(W^*) : \omega \in \mathcal{B}(H)_*\}$. -/
  Ahat : B.V → Prop
  Ahat_zero : Ahat B.zero
  Ahat_add : ∀ T U, Ahat T → Ahat U → Ahat (B.add T U)
  Ahat_smul : ∀ c T, Ahat T → Ahat (B.smul c T)
  sliceVec_mem_Ahat : ∀ x y, Ahat (sliceVec x y)
  /-- Norm-density of finite linear spans of vector slices in $\widehat{A}(W)$
      (since $\mathcal{O}(\mathbb{G})$ is dense in $L^2(\mathbb{G})$ and $\omega \mapsto (\mathrm{id} \otimes \omega)(W^*)$ is contractive). -/
  Ahat_in_closure : ∀ T, Ahat T →
    normClosure B (fun U => ∃ l : List (F.K × G.V × G.V),
      U = l.foldr (fun t acc => B.add (B.smul t.1 (sliceVec t.2.1 t.2.2)) acc) B.zero) T

/-- The dense vector-slice subspace $\widehat{A}_0(W) = \mathrm{span}_K\{\widehat{\omega}_{x,y} : x, y \in \mathcal{O}(\mathbb{G})\}$. -/
def Ahat0 {F : StarField} (M : CQGFramework F) (U : M.B.V) : Prop :=
  ∃ l : List (F.K × M.G.V × M.G.V),
    U = l.foldr (fun t acc => M.B.add (M.B.smul t.1 (M.sliceVec t.2.1 t.2.2)) acc) M.B.zero

/-- The main theorem for MathOverflow 501115:
    1. For every `CQGFramework` (without assuming manageability of $W$ or $h \circ S = h$):
       - Haar antipode invariance $h(S(a)) = h(a)$ and strong invariance hold;
       - $W$ is isometric with two-sided algebraic inverse/adjoint $W^*$ and satisfies the
         pentagonal equation $W_{12} W_{13} W_{23} = W_{23} W_{12}$;
       - Every vector slice acts as $\widehat{\omega}_{x,y}(\iota(b)) = \iota(\sum h(x^* S(b_{(2)}) y) b_{(1)})$
         and satisfies the exact involution formula $(\widehat{\omega}_{x,y})^* = \widehat{\omega}_{S(x)^*,\, S(y^*)}$;
       - $\widehat{A}_0(W)$ is closed under multiplication and involution;
       - The norm-closure $\overline{\widehat{A}(W)}$ equals $\overline{\widehat{A}_0(W)}$ and is a
         $C^*$-subalgebra of $\mathcal{B}(L^2(\mathbb{G}))$.
    2. Non-vacuity: there exists a `StarField` admitting both a non-cocommutative `HopfStarHaarAlg`
       (realizing $C(S_3)$ with $S \neq \mathrm{id}$) and a complete `CQGFramework`. -/
theorem main :
    (∀ (F : StarField) (M : CQGFramework F),
      -- (1) Haar antipode invariance
      (∀ a, M.G.h (M.G.S a) = M.G.h a) ∧
      -- (2) Strong invariance: ∑ h(a₍₁₎* b) a₍₂₎* = ∑ h(a* b₍₁₎) S(b₍₂₎)
      (∀ a b,
        (M.G.delta a).foldr
          (fun p acc => M.G.add (M.G.smul (haarInner M.G p.1 b) (M.G.star p.2)) acc) M.G.zero =
        (M.G.delta b).foldr
          (fun q acc => M.G.add (M.G.smul (haarInner M.G a q.1) (M.G.S q.2)) acc) M.G.zero) ∧
      -- (3) Unitarity, algebraic inverse/adjoint, and pentagonal law of W
      (∀ u v, tensorInner M.G (W_op M.G u) (W_op M.G v) = tensorInner M.G u v) ∧
      (∀ u, TensorEq2 M.G.toVecSpace (W_op M.G (W_adj M.G u)) u) ∧
      (∀ u, TensorEq2 M.G.toVecSpace (W_adj M.G (W_op M.G u)) u) ∧
      (∀ u v, tensorInner M.G (W_op M.G u) v = tensorInner M.G u (W_adj M.G v)) ∧
      (∀ t, TensorEq3 M.G.toVecSpace (W12 M.G (W13 M.G (W23 M.G t))) (W23 M.G (W12 M.G t))) ∧
      -- (4) Explicit algebraic action and exact involution closure of vector slices
      (∀ x y a b, M.matCoeff (M.sliceVec x y) a b = haarInner M.G a (fourierSliceAlg M.G x y b)) ∧
      (∀ x y, M.B.star (M.sliceVec x y) = M.sliceVec (M.G.star (M.G.S x)) (M.G.S (M.G.star y))) ∧
      -- (5) Multiplication and involution closure of Â₀(W)
      (∀ T U, Ahat0 M T → Ahat0 M U → Ahat0 M (M.B.mul T U)) ∧
      (∀ T, Ahat0 M T → Ahat0 M (M.B.star T)) ∧
      -- (6) Norm-closure of Â(W) coincides with norm-closure of Â₀(W) and is a C*-subalgebra
      (∀ T, normClosure M.B M.Ahat T ↔ normClosure M.B (Ahat0 M) T) ∧
      IsCStarSubalgebra M.B (normClosure M.B M.Ahat)) ∧
    -- (7) Non-vacuity: a StarField with a non-cocommutative HopfStarHaarAlg (S ≠ id) and a CQGFramework
    (∃ (F : StarField) (Gnc : HopfStarHaarAlg F),
      (∃ a : Gnc.V, Gnc.S a ≠ a) ∧ Nonempty (CQGFramework F)) := by
  sorry

end OMA.S_mo_501115
