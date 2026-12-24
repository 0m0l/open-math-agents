import Mathlib.Init

namespace OMA.S_mo_177645

/-!
# (Co)Homology of Groups vs. Lie Algebras: Polynomial Rings

This file formalizes the core Lie-algebraic and cohomological phenomena behind
the divergence between group homology homotopy invariance for $SL_2(K[T])$
(via Nagao's amalgam $SL_2(K[T]) \cong SL_2(K) \ast_{B_2(K)} B_2(K[T])$) and
the behavior of current Lie algebras $\mathfrak{sl}_2 \otimes_K R$ over
polynomial rings $R = K[T]$ and $R = K[T_1, T_2]$ for an arbitrary field $K$
of characteristic $0$:

1. **Failure of the Lie-Algebra Amalgam Decomposition**:
   Unlike Nagao's theorem for $SL_2(K[T])$, the current Lie algebra
   $\mathfrak{sl}_2(K[T])$ is *not* the categorical pushout (amalgamated free
   product) $\mathfrak{sl}_2(K) \ast_{\mathfrak{b}_2(K)} \mathfrak{b}_2(K[T])$
   in the category of $K$-Lie algebras; moreover, for *any* pushout
   $(P, \iota_1, \iota_2)$ of $\mathfrak{sl}_2(K) \leftarrow \mathfrak{b}_2(K)
   \rightarrow \mathfrak{b}_2(K[T])$, the induced canonical Lie homomorphism
   $\Psi : P \to \mathfrak{sl}_2(K[T])$ cannot be an isomorphism.
2. **Chevalley–Eilenberg Cohomology of $\mathfrak{sl}_2(K)$**:
   $H^1(\mathfrak{sl}_2(K), K) = 0$, $H^2(\mathfrak{sl}_2(K), K) = 0$
   (Whitehead's lemmas), and $H^3(\mathfrak{sl}_2(K), K) \neq 0$ (witnessed by
   the Cartan $3$-cocycle $\eta(x, y, z) = \kappa(x, [y, z])$).
3. **Kassel Universal Central Extensions & Exact Coboundary Criterion**:
   For every commutative $K$-algebra $R$ and every Connes cyclic $1$-cocycle
   $\alpha : R \times R \to K$, the Kassel form
   $\Psi_\alpha(x \otimes f, y \otimes g) = \kappa(x, y)\,\alpha(f, g)$ is a
   Chevalley–Eilenberg $2$-cocycle on $\mathfrak{sl}_2(R)$, and $\Psi_\alpha$
   is a $2$-coboundary if and only if $\alpha = 0$.
4. **One-Variable Current Algebra $\mathfrak{sl}_2(K[T])$ vs. Positive-Degree
   Garland–Lepowsky Subalgebra $\mathfrak{sl}_2 \otimes T K[T]$**:
   $H^1(\mathfrak{sl}_2(K[T]), K) = 0$ and every cyclic $1$-cocycle on $K[T]$
   vanishes identically ($HC^1(K[T]) = 0$), whereas the positive-degree ideal
   $\mathfrak{sl}_2 \otimes T K[T]$ admits $3$ linearly independent $1$-cocycles
   (the degree-$1$ Garland–Lepowsky class).
5. **Two-Variable Current Algebra $\mathfrak{sl}_2(K[T_1, T_2])$**:
   For every $(m, n) \in \mathbb{N}^2$, the Jacobian functional
   $\alpha_{m,n}(f, g) = [T_1^m T_2^n](\partial_1 f\,\partial_2 g -
   \partial_2 f\,\partial_1 g)$ is a cyclic $1$-cocycle on $K[T_1, T_2]$, and
   the resulting Kassel $2$-cocycles $\{\Psi_{\alpha_{m,n}}\}_{m,n \in \mathbb{N}}$
   are $K$-linearly independent modulo $2$-coboundaries, establishing
   $\dim_K H^2(\mathfrak{sl}_2(K[T_1, T_2]), K) = \infty$.
-/

/-- Canonical natural-number embedding into an additive monoid with `zero` and `one`. -/
def ofNatAux {α : Type} (z o : α) (add : α → α → α) : Nat → α
  | 0 => z
  | n + 1 => add (ofNatAux z o add n) o

/-- A field of characteristic `0` specified from first principles. -/
structure CharZeroFieldData where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_comm : ∀ a b, add a b = add b a
  neg_add_cancel : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  nat_ne_zero : ∀ n : Nat, ofNatAux zero one add (n + 1) ≠ zero

/-- Finite sum `f 0 + f 1 + ... + f (n - 1)` in `K`. -/
def finSum (K : CharZeroFieldData) (f : Nat → K.Carrier) : Nat → K.Carrier
  | 0 => K.zero
  | n + 1 => K.add (finSum K f n) (f n)

/-- Operations of a commutative `K`-algebra. -/
structure CommAlgOps (K : CharZeroFieldData) where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  smul : K.Carrier → Carrier → Carrier

/-- Axioms of a commutative associative unital `K`-algebra. -/
def IsCommAlg {K : CharZeroFieldData} (R : CommAlgOps K) : Prop :=
  (∀ a b c, R.add (R.add a b) c = R.add a (R.add b c)) ∧
  (∀ a, R.add R.zero a = a) ∧
  (∀ a, R.add a R.zero = a) ∧
  (∀ a b, R.add a b = R.add b a) ∧
  (∀ a, R.add (R.neg a) a = R.zero) ∧
  (∀ a b c, R.mul (R.mul a b) c = R.mul a (R.mul b c)) ∧
  (∀ a, R.mul R.one a = a) ∧
  (∀ a, R.mul a R.one = a) ∧
  (∀ a b, R.mul a b = R.mul b a) ∧
  (∀ a b c, R.mul a (R.add b c) = R.add (R.mul a b) (R.mul a c)) ∧
  (∀ c a b, R.smul c (R.add a b) = R.add (R.smul c a) (R.smul c b)) ∧
  (∀ c d a, R.smul (K.add c d) a = R.add (R.smul c a) (R.smul d a)) ∧
  (∀ c d a, R.smul (K.mul c d) a = R.smul c (R.smul d a)) ∧
  (∀ a, R.smul K.one a = a) ∧
  (∀ c a b, R.mul (R.smul c a) b = R.smul c (R.mul a b))

/-- The base field `K` viewed as a commutative `K`-algebra. -/
abbrev baseAlgOps (K : CharZeroFieldData) : CommAlgOps K where
  Carrier := K.Carrier
  zero := K.zero
  one := K.one
  add := K.add
  neg := K.neg
  mul := K.mul
  smul := K.mul

/-- Univariate polynomials `K[T]` as finitely supported sequences `Nat → K`. -/
abbrev Poly1 (K : CharZeroFieldData) : Type :=
  { f : Nat → K.Carrier // ∃ N : Nat, ∀ n, N ≤ n → f n = K.zero }

/-- Constant univariate polynomial. -/
def poly1Const (K : CharZeroFieldData) (c : K.Carrier) : Poly1 K :=
  ⟨fun n => if n = 0 then c else K.zero,
   ⟨1, fun n hn => by
     have hne : n ≠ 0 := by omega
     simp [hne]⟩⟩

/-- Addition of univariate polynomials. -/
def poly1Add (K : CharZeroFieldData) (p q : Poly1 K) : Poly1 K :=
  ⟨fun n => K.add (p.1 n) (q.1 n),
   by
     rcases p.2 with ⟨N₁, h₁⟩
     rcases q.2 with ⟨N₂, h₂⟩
     refine ⟨Nat.max N₁ N₂, fun n hn => ?_⟩
     dsimp only
     rw [h₁ n (Nat.le_trans (Nat.le_max_left N₁ N₂) hn),
         h₂ n (Nat.le_trans (Nat.le_max_right N₁ N₂) hn), K.add_zero]⟩

/-- Negation of univariate polynomials. -/
def poly1Neg (K : CharZeroFieldData) (p : Poly1 K) : Poly1 K :=
  ⟨fun n => K.neg (p.1 n),
   by
     rcases p.2 with ⟨N, h⟩
     refine ⟨N, fun n hn => ?_⟩
     dsimp only
     rw [h n hn]
     have hz := K.neg_add_cancel K.zero
     rw [K.add_zero] at hz
     exact hz⟩

/-- Scalar multiplication of univariate polynomials. -/
def poly1Smul (K : CharZeroFieldData) (c : K.Carrier) (p : Poly1 K) : Poly1 K :=
  ⟨fun n => K.mul c (p.1 n),
   by
     rcases p.2 with ⟨N, h⟩
     refine ⟨N, fun n hn => ?_⟩
     dsimp only
     rw [h n hn]
     have h1 : K.add (K.mul c K.zero) (K.mul c K.zero) = K.mul c K.zero := by
       rw [← K.left_distrib, K.add_zero]
     have h2 := congrArg (K.add (K.neg (K.mul c K.zero))) h1
     rw [← K.add_assoc, K.neg_add_cancel, K.zero_add] at h2
     exact h2⟩

/-- Cauchy product of univariate polynomials. -/
def poly1Mul (K : CharZeroFieldData) (p q : Poly1 K) : Poly1 K :=
  ⟨fun n => finSum K (fun i => K.mul (p.1 i) (q.1 (n - i))) (n + 1),
   by
     rcases p.2 with ⟨N₁, h₁⟩
     rcases q.2 with ⟨N₂, h₂⟩
     have hmul0 : ∀ a, K.mul a K.zero = K.zero := fun a => by
       have e1 : K.add (K.mul a K.zero) (K.mul a K.zero) = K.mul a K.zero := by
         rw [← K.left_distrib, K.add_zero]
       have e2 := congrArg (K.add (K.neg (K.mul a K.zero))) e1
       rw [← K.add_assoc, K.neg_add_cancel, K.zero_add] at e2
       exact e2
     have hsum0 : ∀ (f : Nat → K.Carrier) (m : Nat),
         (∀ i, i < m → f i = K.zero) → finSum K f m = K.zero := by
       intro f m
       induction m with
       | zero => intro _; rfl
       | succ k ih =>
           intro hf
           dsimp [finSum]
           rw [ih (fun i hi => hf i (Nat.lt_succ_of_lt hi)),
               hf k (Nat.lt_succ_self k), K.zero_add]
     refine ⟨N₁ + N₂, fun n hn => ?_⟩
     dsimp only
     apply hsum0
     intro i _
     by_cases hi : N₁ ≤ i
     · rw [h₁ i hi, K.mul_comm, hmul0]
     · have hsub : N₂ ≤ n - i := by omega
       rw [h₂ (n - i) hsub, hmul0]⟩

/-- The univariate polynomial algebra `K[T]`. -/
abbrev poly1AlgOps (K : CharZeroFieldData) : CommAlgOps K where
  Carrier := Poly1 K
  zero := poly1Const K K.zero
  one := poly1Const K K.one
  add := poly1Add K
  neg := poly1Neg K
  mul := poly1Mul K
  smul := poly1Smul K

/-- Bivariate polynomials `K[T₁, T₂]` as finitely supported arrays `Nat → Nat → K`. -/
abbrev Poly2 (K : CharZeroFieldData) : Type :=
  { f : Nat → Nat → K.Carrier // ∃ N : Nat, ∀ i j, N ≤ i ∨ N ≤ j → f i j = K.zero }

/-- Constant bivariate polynomial. -/
def poly2Const (K : CharZeroFieldData) (c : K.Carrier) : Poly2 K :=
  ⟨fun i j => if i = 0 ∧ j = 0 then c else K.zero,
   ⟨1, fun i j hij => by
     have hne : ¬ (i = 0 ∧ j = 0) := by omega
     simp [hne]⟩⟩

/-- Addition of bivariate polynomials. -/
def poly2Add (K : CharZeroFieldData) (p q : Poly2 K) : Poly2 K :=
  ⟨fun i j => K.add (p.1 i j) (q.1 i j),
   by
     rcases p.2 with ⟨N₁, h₁⟩
     rcases q.2 with ⟨N₂, h₂⟩
     refine ⟨Nat.max N₁ N₂, fun i j hij => ?_⟩
     dsimp only
     have h1 : N₁ ≤ i ∨ N₁ ≤ j := by
       rcases hij with hi | hj
       · exact Or.inl (Nat.le_trans (Nat.le_max_left N₁ N₂) hi)
       · exact Or.inr (Nat.le_trans (Nat.le_max_left N₁ N₂) hj)
     have h2 : N₂ ≤ i ∨ N₂ ≤ j := by
       rcases hij with hi | hj
       · exact Or.inl (Nat.le_trans (Nat.le_max_right N₁ N₂) hi)
       · exact Or.inr (Nat.le_trans (Nat.le_max_right N₁ N₂) hj)
     rw [h₁ i j h1, h₂ i j h2, K.add_zero]⟩

/-- Negation of bivariate polynomials. -/
def poly2Neg (K : CharZeroFieldData) (p : Poly2 K) : Poly2 K :=
  ⟨fun i j => K.neg (p.1 i j),
   by
     rcases p.2 with ⟨N, h⟩
     refine ⟨N, fun i j hij => ?_⟩
     dsimp only
     rw [h i j hij]
     have hz := K.neg_add_cancel K.zero
     rw [K.add_zero] at hz
     exact hz⟩

/-- Scalar multiplication of bivariate polynomials. -/
def poly2Smul (K : CharZeroFieldData) (c : K.Carrier) (p : Poly2 K) : Poly2 K :=
  ⟨fun i j => K.mul c (p.1 i j),
   by
     rcases p.2 with ⟨N, h⟩
     refine ⟨N, fun i j hij => ?_⟩
     dsimp only
     rw [h i j hij]
     have h1 : K.add (K.mul c K.zero) (K.mul c K.zero) = K.mul c K.zero := by
       rw [← K.left_distrib, K.add_zero]
     have h2 := congrArg (K.add (K.neg (K.mul c K.zero))) h1
     rw [← K.add_assoc, K.neg_add_cancel, K.zero_add] at h2
     exact h2⟩

/-- 2D Cauchy product of bivariate polynomials. -/
def poly2Mul (K : CharZeroFieldData) (p q : Poly2 K) : Poly2 K :=
  ⟨fun i j =>
     finSum K (fun a =>
       finSum K (fun b => K.mul (p.1 a b) (q.1 (i - a) (j - b))) (j + 1)) (i + 1),
   by
     rcases p.2 with ⟨N₁, h₁⟩
     rcases q.2 with ⟨N₂, h₂⟩
     have hmul0 : ∀ a, K.mul a K.zero = K.zero := fun a => by
       have e1 : K.add (K.mul a K.zero) (K.mul a K.zero) = K.mul a K.zero := by
         rw [← K.left_distrib, K.add_zero]
       have e2 := congrArg (K.add (K.neg (K.mul a K.zero))) e1
       rw [← K.add_assoc, K.neg_add_cancel, K.zero_add] at e2
       exact e2
     have hsum0 : ∀ (f : Nat → K.Carrier) (m : Nat),
         (∀ k, k < m → f k = K.zero) → finSum K f m = K.zero := by
       intro f m
       induction m with
       | zero => intro _; rfl
       | succ k ih =>
           intro hf
           dsimp [finSum]
           rw [ih (fun r hr => hf r (Nat.lt_succ_of_lt hr)),
               hf k (Nat.lt_succ_self k), K.zero_add]
     refine ⟨N₁ + N₂, fun i j hij => ?_⟩
     dsimp only
     apply hsum0
     intro a _
     apply hsum0
     intro b _
     rcases hij with hi | hj
     · by_cases ha : N₁ ≤ a
       · rw [h₁ a b (Or.inl ha), K.mul_comm, hmul0]
       · have hsub : N₂ ≤ i - a := by omega
         rw [h₂ (i - a) (j - b) (Or.inl hsub), hmul0]
     · by_cases hb : N₁ ≤ b
       · rw [h₁ a b (Or.inr hb), K.mul_comm, hmul0]
       · have hsub : N₂ ≤ j - b := by omega
         rw [h₂ (i - a) (j - b) (Or.inr hsub), hmul0]⟩

/-- Partial derivative `∂/∂T₁` on `K[T₁, T₂]`. -/
def poly2D1 (K : CharZeroFieldData) (p : Poly2 K) : Poly2 K :=
  ⟨fun i j => K.mul (ofNatAux K.zero K.one K.add (i + 1)) (p.1 (i + 1) j),
   by
     rcases p.2 with ⟨N, h⟩
     refine ⟨N, fun i j hij => ?_⟩
     dsimp only
     have h' : N ≤ i + 1 ∨ N ≤ j := by
       rcases hij with hi | hj
       · exact Or.inl (Nat.le_succ_of_le hi)
       · exact Or.inr hj
     rw [h (i + 1) j h']
     have e1 : K.add (K.mul (ofNatAux K.zero K.one K.add (i + 1)) K.zero)
                     (K.mul (ofNatAux K.zero K.one K.add (i + 1)) K.zero) =
               K.mul (ofNatAux K.zero K.one K.add (i + 1)) K.zero := by
       rw [← K.left_distrib, K.add_zero]
     have e2 := congrArg (K.add (K.neg (K.mul (ofNatAux K.zero K.one K.add (i + 1)) K.zero))) e1
     rw [← K.add_assoc, K.neg_add_cancel, K.zero_add] at e2
     exact e2⟩

/-- Partial derivative `∂/∂T₂` on `K[T₁, T₂]`. -/
def poly2D2 (K : CharZeroFieldData) (p : Poly2 K) : Poly2 K :=
  ⟨fun i j => K.mul (ofNatAux K.zero K.one K.add (j + 1)) (p.1 i (j + 1)),
   by
     rcases p.2 with ⟨N, h⟩
     refine ⟨N, fun i j hij => ?_⟩
     dsimp only
     have h' : N ≤ i ∨ N ≤ j + 1 := by
       rcases hij with hi | hj
       · exact Or.inl hi
       · exact Or.inr (Nat.le_succ_of_le hj)
     rw [h i (j + 1) h']
     have e1 : K.add (K.mul (ofNatAux K.zero K.one K.add (j + 1)) K.zero)
                     (K.mul (ofNatAux K.zero K.one K.add (j + 1)) K.zero) =
               K.mul (ofNatAux K.zero K.one K.add (j + 1)) K.zero := by
       rw [← K.left_distrib, K.add_zero]
     have e2 := congrArg (K.add (K.neg (K.mul (ofNatAux K.zero K.one K.add (j + 1)) K.zero))) e1
     rw [← K.add_assoc, K.neg_add_cancel, K.zero_add] at e2
     exact e2⟩

/-- The bivariate polynomial algebra `K[T₁, T₂]`. -/
abbrev poly2AlgOps (K : CharZeroFieldData) : CommAlgOps K where
  Carrier := Poly2 K
  zero := poly2Const K K.zero
  one := poly2Const K K.one
  add := poly2Add K
  neg := poly2Neg K
  mul := poly2Mul K
  smul := poly2Smul K

/-- Operations of a `K`-Lie algebra. -/
structure LieAlgOps (K : CharZeroFieldData) where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : K.Carrier → Carrier → Carrier
  bracket : Carrier → Carrier → Carrier

/-- Axioms of a `K`-Lie algebra (vector space + left-bilinear alternating bracket + Jacobi). -/
def IsLieAlg {K : CharZeroFieldData} (L : LieAlgOps K) : Prop :=
  (∀ x y z, L.add (L.add x y) z = L.add x (L.add y z)) ∧
  (∀ x, L.add L.zero x = x) ∧
  (∀ x, L.add x L.zero = x) ∧
  (∀ x y, L.add x y = L.add y x) ∧
  (∀ x, L.add (L.neg x) x = L.zero) ∧
  (∀ c x y, L.smul c (L.add x y) = L.add (L.smul c x) (L.smul c y)) ∧
  (∀ c d x, L.smul (K.add c d) x = L.add (L.smul c x) (L.smul d x)) ∧
  (∀ c d x, L.smul (K.mul c d) x = L.smul c (L.smul d x)) ∧
  (∀ x, L.smul K.one x = x) ∧
  (∀ x y z, L.bracket (L.add x y) z = L.add (L.bracket x z) (L.bracket y z)) ∧
  (∀ c x y, L.bracket (L.smul c x) y = L.smul c (L.bracket x y)) ∧
  (∀ x y z, L.bracket x (L.add y z) = L.add (L.bracket x y) (L.bracket x z)) ∧
  (∀ c x y, L.bracket x (L.smul c y) = L.smul c (L.bracket x y)) ∧
  (∀ x, L.bracket x x = L.zero) ∧
  (∀ x y z,
    L.add (L.add (L.bracket x (L.bracket y z)) (L.bracket y (L.bracket z x)))
          (L.bracket z (L.bracket x y)) = L.zero)

/-- A `K`-Lie algebra homomorphism. -/
def IsLieHom {K : CharZeroFieldData} {L₁ L₂ : LieAlgOps K}
    (f : L₁.Carrier → L₂.Carrier) : Prop :=
  (∀ x y, f (L₁.add x y) = L₂.add (f x) (f y)) ∧
  (∀ c x, f (L₁.smul c x) = L₂.smul c (f x)) ∧
  (∀ x y, f (L₁.bracket x y) = L₂.bracket (f x) (f y))

/-- A `K`-Lie algebra isomorphism. -/
def IsLieIso {K : CharZeroFieldData} {L₁ L₂ : LieAlgOps K}
    (f : L₁.Carrier → L₂.Carrier) : Prop :=
  IsLieHom f ∧
  ∃ g : L₂.Carrier → L₁.Carrier,
    IsLieHom g ∧ (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y)

/-- Categorical pushout (amalgamated free product) in the category of `K`-Lie algebras. -/
def IsLiePushout {K : CharZeroFieldData} {A B C P : LieAlgOps K}
    (i₁ : A.Carrier → B.Carrier) (i₂ : A.Carrier → C.Carrier)
    (j₁ : B.Carrier → P.Carrier) (j₂ : C.Carrier → P.Carrier) : Prop :=
  IsLieAlg P ∧ IsLieHom j₁ ∧ IsLieHom j₂ ∧
  (∀ a, j₁ (i₁ a) = j₂ (i₂ a)) ∧
  ∀ (Q : LieAlgOps K) (f₁ : B.Carrier → Q.Carrier) (f₂ : C.Carrier → Q.Carrier),
    IsLieAlg Q → IsLieHom f₁ → IsLieHom f₂ →
    (∀ a, f₁ (i₁ a) = f₂ (i₂ a)) →
    ∃ h : P.Carrier → Q.Carrier,
      IsLieHom h ∧ (∀ b, h (j₁ b) = f₁ b) ∧ (∀ c, h (j₂ c) = f₂ c) ∧
      ∀ h' : P.Carrier → Q.Carrier,
        IsLieHom h' → (∀ b, h' (j₁ b) = f₁ b) → (∀ c, h' (j₂ c) = f₂ c) →
        ∀ p, h' p = h p

/-- Current Lie algebra `sl₂(R) = sl₂ ⊗_K R`, with triple `(a, b, c)` representing
    `a·e + b·h + c·f` (traceless `2 × 2` matrix `[[b, a], [c, -b]]`). -/
abbrev sl2Ops {K : CharZeroFieldData} (R : CommAlgOps K) : LieAlgOps K where
  Carrier := R.Carrier × R.Carrier × R.Carrier
  zero := (R.zero, R.zero, R.zero)
  add x y := (R.add x.1 y.1, R.add x.2.1 y.2.1, R.add x.2.2 y.2.2)
  neg x := (R.neg x.1, R.neg x.2.1, R.neg x.2.2)
  smul c x := (R.smul c x.1, R.smul c x.2.1, R.smul c x.2.2)
  bracket x y :=
    let da := R.add (R.mul x.2.1 y.1) (R.neg (R.mul x.1 y.2.1))
    let db := R.add (R.mul x.1 y.2.2) (R.neg (R.mul x.2.2 y.1))
    let dc := R.add (R.mul x.2.2 y.2.1) (R.neg (R.mul x.2.1 y.2.2))
    (R.add da da, db, R.add dc dc)

/-- Borel subalgebra `b₂(R) ⊂ sl₂(R)` of upper-triangular traceless matrices `(a, b, 0)`. -/
abbrev b2Ops {K : CharZeroFieldData} (R : CommAlgOps K) : LieAlgOps K where
  Carrier := R.Carrier × R.Carrier
  zero := (R.zero, R.zero)
  add x y := (R.add x.1 y.1, R.add x.2 y.2)
  neg x := (R.neg x.1, R.neg x.2)
  smul c x := (R.smul c x.1, R.smul c x.2)
  bracket x y :=
    let da := R.add (R.mul x.2 y.1) (R.neg (R.mul x.1 y.2))
    (R.add da da, R.zero)

/-- Polynomials in `T·K[T]` (vanishing constant term). -/
abbrev Poly1Plus (K : CharZeroFieldData) : Type :=
  { p : Poly1 K // p.1 0 = K.zero }

/-- Addition in `T·K[T]`. -/
def poly1PlusAdd (K : CharZeroFieldData) (p q : Poly1Plus K) : Poly1Plus K :=
  ⟨poly1Add K p.1 q.1, by dsimp [poly1Add]; rw [p.2, q.2, K.add_zero]⟩

/-- Negation in `T·K[T]`. -/
def poly1PlusNeg (K : CharZeroFieldData) (p : Poly1Plus K) : Poly1Plus K :=
  ⟨poly1Neg K p.1, by
    dsimp [poly1Neg]
    rw [p.2]
    have hz := K.neg_add_cancel K.zero
    rw [K.add_zero] at hz
    exact hz⟩

/-- Scalar multiplication in `T·K[T]`. -/
def poly1PlusSmul (K : CharZeroFieldData) (c : K.Carrier) (p : Poly1Plus K) : Poly1Plus K :=
  ⟨poly1Smul K c p.1, by
    dsimp [poly1Smul]
    rw [p.2]
    have e1 : K.add (K.mul c K.zero) (K.mul c K.zero) = K.mul c K.zero := by
      rw [← K.left_distrib, K.add_zero]
    have e2 := congrArg (K.add (K.neg (K.mul c K.zero))) e1
    rw [← K.add_assoc, K.neg_add_cancel, K.zero_add] at e2
    exact e2⟩

/-- Multiplication in `T·K[T]`. -/
def poly1PlusMul (K : CharZeroFieldData) (p q : Poly1Plus K) : Poly1Plus K :=
  ⟨poly1Mul K p.1 q.1, by
    dsimp [poly1Mul, finSum]
    rw [p.2, K.mul_comm]
    have e1 : K.add (K.mul (q.1.1 0) K.zero) (K.mul (q.1.1 0) K.zero) =
              K.mul (q.1.1 0) K.zero := by
      rw [← K.left_distrib, K.add_zero]
    have e2 := congrArg (K.add (K.neg (K.mul (q.1.1 0) K.zero))) e1
    rw [← K.add_assoc, K.neg_add_cancel, K.zero_add] at e2
    rw [e2, K.zero_add]⟩

/-- Positive-degree Garland–Lepowsky current subalgebra `sl₂ ⊗ T·K[T]`. -/
abbrev sl2PlusOps (K : CharZeroFieldData) : LieAlgOps K where
  Carrier := Poly1Plus K × Poly1Plus K × Poly1Plus K
  zero :=
    let z : Poly1Plus K := ⟨poly1Const K K.zero, rfl⟩
    (z, z, z)
  add x y := (poly1PlusAdd K x.1 y.1, poly1PlusAdd K x.2.1 y.2.1, poly1PlusAdd K x.2.2 y.2.2)
  neg x := (poly1PlusNeg K x.1, poly1PlusNeg K x.2.1, poly1PlusNeg K x.2.2)
  smul c x := (poly1PlusSmul K c x.1, poly1PlusSmul K c x.2.1, poly1PlusSmul K c x.2.2)
  bracket x y :=
    let da := poly1PlusAdd K (poly1PlusMul K x.2.1 y.1) (poly1PlusNeg K (poly1PlusMul K x.1 y.2.1))
    let db := poly1PlusAdd K (poly1PlusMul K x.1 y.2.2) (poly1PlusNeg K (poly1PlusMul K x.2.2 y.1))
    let dc := poly1PlusAdd K (poly1PlusMul K x.2.2 y.2.1) (poly1PlusNeg K (poly1PlusMul K x.2.1 y.2.2))
    (poly1PlusAdd K da da, db, poly1PlusAdd K dc dc)

/-- Inclusion `b₂(K) ↪ sl₂(K)`. -/
def b2InclSl2 (K : CharZeroFieldData) :
    (b2Ops (baseAlgOps K)).Carrier → (sl2Ops (baseAlgOps K)).Carrier :=
  fun x => (x.1, x.2, K.zero)

/-- Constant-polynomial inclusion `b₂(K) ↪ b₂(K[T])`. -/
def b2ConstIncl (K : CharZeroFieldData) :
    (b2Ops (baseAlgOps K)).Carrier → (b2Ops (poly1AlgOps K)).Carrier :=
  fun x => (poly1Const K x.1, poly1Const K x.2)

/-- Constant-polynomial inclusion `sl₂(K) ↪ sl₂(K[T])`. -/
def sl2ConstIncl (K : CharZeroFieldData) :
    (sl2Ops (baseAlgOps K)).Carrier → (sl2Ops (poly1AlgOps K)).Carrier :=
  fun x => (poly1Const K x.1, poly1Const K x.2.1, poly1Const K x.2.2)

/-- Inclusion `b₂(K[T]) ↪ sl₂(K[T])`. -/
def b2PolyInclSl2Poly (K : CharZeroFieldData) :
    (b2Ops (poly1AlgOps K)).Carrier → (sl2Ops (poly1AlgOps K)).Carrier :=
  fun x => (x.1, x.2, poly1Const K K.zero)

/-- `K`-linear functional on a `K`-Lie algebra. -/
def IsLinearForm {K : CharZeroFieldData} (L : LieAlgOps K)
    (β : L.Carrier → K.Carrier) : Prop :=
  (∀ x y, β (L.add x y) = K.add (β x) (β y)) ∧
  (∀ c x, β (L.smul c x) = K.mul c (β x))

/-- Chevalley–Eilenberg `1`-cocycle with trivial coefficients `K`. -/
def IsCE1Cocycle {K : CharZeroFieldData} (L : LieAlgOps K)
    (β : L.Carrier → K.Carrier) : Prop :=
  IsLinearForm L β ∧ ∀ x y, β (L.bracket x y) = K.zero

/-- Alternating `K`-bilinear form on a `K`-Lie algebra. -/
def IsAltBilinear {K : CharZeroFieldData} (L : LieAlgOps K)
    (ω : L.Carrier → L.Carrier → K.Carrier) : Prop :=
  (∀ x y z, ω (L.add x y) z = K.add (ω x z) (ω y z)) ∧
  (∀ c x y, ω (L.smul c x) y = K.mul c (ω x y)) ∧
  (∀ x y z, ω x (L.add y z) = K.add (ω x y) (ω x z)) ∧
  (∀ c x y, ω x (L.smul c y) = K.mul c (ω x y)) ∧
  (∀ x, ω x x = K.zero)

/-- Chevalley–Eilenberg `2`-cocycle with trivial coefficients `K`. -/
def IsCE2Cocycle {K : CharZeroFieldData} (L : LieAlgOps K)
    (ω : L.Carrier → L.Carrier → K.Carrier) : Prop :=
  IsAltBilinear L ω ∧
  ∀ x y z,
    K.add (K.add (ω (L.bracket x y) z) (ω (L.bracket y z) x))
          (ω (L.bracket z x) y) = K.zero

/-- Chevalley–Eilenberg `2`-coboundary with trivial coefficients `K`. -/
def IsCE2Coboundary {K : CharZeroFieldData} (L : LieAlgOps K)
    (ω : L.Carrier → L.Carrier → K.Carrier) : Prop :=
  ∃ β : L.Carrier → K.Carrier,
    IsLinearForm L β ∧ ∀ x y, ω x y = β (L.bracket x y)

/-- Alternating `K`-trilinear form on a `K`-Lie algebra. -/
def IsAltTrilinear {K : CharZeroFieldData} (L : LieAlgOps K)
    (η : L.Carrier → L.Carrier → L.Carrier → K.Carrier) : Prop :=
  (∀ x₁ x₂ y z, η (L.add x₁ x₂) y z = K.add (η x₁ y z) (η x₂ y z)) ∧
  (∀ c x y z, η (L.smul c x) y z = K.mul c (η x y z)) ∧
  (∀ x y₁ y₂ z, η x (L.add y₁ y₂) z = K.add (η x y₁ z) (η x y₂ z)) ∧
  (∀ c x y z, η x (L.smul c y) z = K.mul c (η x y z)) ∧
  (∀ x y z₁ z₂, η x y (L.add z₁ z₂) = K.add (η x y z₁) (η x y z₂)) ∧
  (∀ c x y z, η x y (L.smul c z) = K.mul c (η x y z)) ∧
  (∀ x y, η x x y = K.zero) ∧
  (∀ x y, η x y y = K.zero)

/-- Chevalley–Eilenberg `3`-cocycle with trivial coefficients `K`. -/
def IsCE3Cocycle {K : CharZeroFieldData} (L : LieAlgOps K)
    (η : L.Carrier → L.Carrier → L.Carrier → K.Carrier) : Prop :=
  IsAltTrilinear L η ∧
  ∀ x y z w,
    K.add
      (K.add
        (K.add (η (L.bracket x y) z w) (K.neg (η (L.bracket x z) y w)))
        (K.add (η (L.bracket x w) y z) (η (L.bracket y z) x w)))
      (K.add (K.neg (η (L.bracket y w) x z)) (η (L.bracket z w) x y)) = K.zero

/-- Chevalley–Eilenberg `3`-coboundary with trivial coefficients `K`. -/
def IsCE3Coboundary {K : CharZeroFieldData} (L : LieAlgOps K)
    (η : L.Carrier → L.Carrier → L.Carrier → K.Carrier) : Prop :=
  ∃ α : L.Carrier → L.Carrier → K.Carrier,
    IsAltBilinear L α ∧
    ∀ x y z,
      η x y z =
        K.add (K.add (α (L.bracket x y) z) (α (L.bracket y z) x))
              (α (L.bracket z x) y)

/-- Normalized invariant trace form `κ(X, Y) = tr(XY) = 2 b₁ b₂ + a₁ c₂ + c₁ a₂` on `sl₂(K)`. -/
def killingForm (K : CharZeroFieldData)
    (x y : (sl2Ops (baseAlgOps K)).Carrier) : K.Carrier :=
  K.add (K.add (K.mul x.2.1 y.2.1) (K.mul x.2.1 y.2.1))
        (K.add (K.mul x.1 y.2.2) (K.mul x.2.2 y.1))

/-- The Cartan `3`-form `η(x, y, z) = κ(x, [y, z])` on `sl₂(K)`. -/
def cartan3Form (K : CharZeroFieldData)
    (x y z : (sl2Ops (baseAlgOps K)).Carrier) : K.Carrier :=
  killingForm K x ((sl2Ops (baseAlgOps K)).bracket y z)

/-- A Connes cyclic `1`-cocycle on a commutative `K`-algebra `R`. -/
def IsCyclic1Cocycle {K : CharZeroFieldData} (R : CommAlgOps K)
    (α : R.Carrier → R.Carrier → K.Carrier) : Prop :=
  (∀ f₁ f₂ g, α (R.add f₁ f₂) g = K.add (α f₁ g) (α f₂ g)) ∧
  (∀ c f g, α (R.smul c f) g = K.mul c (α f g)) ∧
  (∀ f g₁ g₂, α f (R.add g₁ g₂) = K.add (α f g₁) (α f g₂)) ∧
  (∀ c f g, α f (R.smul c g) = K.mul c (α f g)) ∧
  (∀ f, α f f = K.zero) ∧
  (∀ f g h,
    K.add (K.add (α (R.mul f g) h) (α (R.mul g h) f)) (α (R.mul h f) g) = K.zero)

/-- Kassel's `2`-cochain `Ψ_α(x ⊗ f, y ⊗ g) = κ(x, y) α(f, g)` on `sl₂(R)`. -/
def kassel2Form {K : CharZeroFieldData} (R : CommAlgOps K)
    (α : R.Carrier → R.Carrier → K.Carrier)
    (x y : (sl2Ops R).Carrier) : K.Carrier :=
  K.add (K.add (α x.2.1 y.2.1) (α x.2.1 y.2.1))
        (K.add (α x.1 y.2.2) (α x.2.2 y.1))

/-- Jacobian cyclic `1`-cocycle `α_{m,n}(f, g) = [T₁^m T₂^n](∂₁f · ∂₂g - ∂₂f · ∂₁g)` on `K[T₁, T₂]`. -/
def jacobianForm (K : CharZeroFieldData) (m n : Nat) (f g : Poly2 K) : K.Carrier :=
  (poly2Add K (poly2Mul K (poly2D1 K f) (poly2D2 K g))
              (poly2Neg K (poly2Mul K (poly2D2 K f) (poly2D1 K g)))).1 m n

/-- Finite `K`-linear combination of Jacobian-Kassel `2`-cocycles on `sl₂(K[T₁, T₂])`. -/
def jacobianKasselCombo (K : CharZeroFieldData) :
    List (K.Carrier × Nat × Nat) →
    (sl2Ops (poly2AlgOps K)).Carrier → (sl2Ops (poly2AlgOps K)).Carrier → K.Carrier
  | [], _, _ => K.zero
  | (c, m, n) :: rest, x, y =>
      K.add (K.mul c (kassel2Form (poly2AlgOps K) (jacobianForm K m n) x y))
            (jacobianKasselCombo K rest x y)

/-- Pairwise distinctness of exponent pairs `(m, n)` in a finite linear combination. -/
def PairwiseDistinctPairs {K : CharZeroFieldData} :
    List (K.Carrier × Nat × Nat) → Prop
  | [] => True
  | t :: rest => (∀ u, u ∈ rest → u.2 ≠ t.2) ∧ PairwiseDistinctPairs rest

theorem main :
    ∀ (K : CharZeroFieldData),
      IsCommAlg (poly1AlgOps K) ∧
      IsCommAlg (poly2AlgOps K) ∧
      (∀ R : CommAlgOps K, IsCommAlg R → IsLieAlg (sl2Ops R) ∧ IsLieAlg (b2Ops R)) ∧
      IsLieAlg (sl2PlusOps K) ∧
      (¬ IsLiePushout (b2InclSl2 K) (b2ConstIncl K) (sl2ConstIncl K) (b2PolyInclSl2Poly K)) ∧
      (∀ (P : LieAlgOps K)
         (ι₁ : (sl2Ops (baseAlgOps K)).Carrier → P.Carrier)
         (ι₂ : (b2Ops (poly1AlgOps K)).Carrier → P.Carrier)
         (Ψ : P.Carrier → (sl2Ops (poly1AlgOps K)).Carrier),
         IsLiePushout (b2InclSl2 K) (b2ConstIncl K) ι₁ ι₂ →
         IsLieHom Ψ →
         (∀ x, Ψ (ι₁ x) = sl2ConstIncl K x) →
         (∀ y, Ψ (ι₂ y) = b2PolyInclSl2Poly K y) →
         ¬ IsLieIso Ψ) ∧
      (∀ β, IsCE1Cocycle (sl2Ops (baseAlgOps K)) β → ∀ x, β x = K.zero) ∧
      (∀ ω, IsCE2Cocycle (sl2Ops (baseAlgOps K)) ω →
            IsCE2Coboundary (sl2Ops (baseAlgOps K)) ω) ∧
      (IsCE3Cocycle (sl2Ops (baseAlgOps K)) (cartan3Form K) ∧
       ¬ IsCE3Coboundary (sl2Ops (baseAlgOps K)) (cartan3Form K)) ∧
      (∀ (R : CommAlgOps K) (α : R.Carrier → R.Carrier → K.Carrier),
         IsCommAlg R → IsCyclic1Cocycle R α →
         IsCE2Cocycle (sl2Ops R) (kassel2Form R α) ∧
         (IsCE2Coboundary (sl2Ops R) (kassel2Form R α) ↔ ∀ f g, α f g = K.zero)) ∧
      (∀ β, IsCE1Cocycle (sl2Ops (poly1AlgOps K)) β → ∀ x, β x = K.zero) ∧
      (∀ α, IsCyclic1Cocycle (poly1AlgOps K) α → ∀ f g, α f g = K.zero) ∧
      (∃ (β₁ β₂ β₃ : (sl2PlusOps K).Carrier → K.Carrier),
         IsCE1Cocycle (sl2PlusOps K) β₁ ∧
         IsCE1Cocycle (sl2PlusOps K) β₂ ∧
         IsCE1Cocycle (sl2PlusOps K) β₃ ∧
         ∀ c₁ c₂ c₃ : K.Carrier,
           (∀ x, K.add (K.add (K.mul c₁ (β₁ x)) (K.mul c₂ (β₂ x)))
                       (K.mul c₃ (β₃ x)) = K.zero) →
           c₁ = K.zero ∧ c₂ = K.zero ∧ c₃ = K.zero) ∧
      (∀ m n : Nat, IsCyclic1Cocycle (poly2AlgOps K) (jacobianForm K m n)) ∧
      (∀ terms : List (K.Carrier × Nat × Nat),
         PairwiseDistinctPairs terms →
         IsCE2Coboundary (sl2Ops (poly2AlgOps K)) (jacobianKasselCombo K terms) →
         ∀ t, t ∈ terms → t.1 = K.zero) := by
  sorry

end OMA.S_mo_177645
