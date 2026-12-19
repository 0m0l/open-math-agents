import Mathlib.Init

namespace OMA.S_mo_262090

/-!
# MO 262090: Is integration smooth?

Let $M$ be a compact smooth manifold and $\varphi : C^\infty(M) \to \mathbb{R}$ be the
integration functional $\varphi(f) = \int_M f \, dV$. In a well-adapted smooth topos
(such as the Cahiers topos $\mathcal{C} = \mathrm{Sh}(\mathbb{C}, J)$ of sheaves on
finitely generated $C^\infty$-rings of the form $C^\infty(N) \otimes_\infty W$ for
manifolds $N$ and Weil algebras $W$), does there exist a smooth morphism
$\overline{\varphi} : R^M \to R$ corresponding to $\varphi$?

The answer is **yes**:
1. **Existence & Full Cahiers Naturality**: Fiberwise integration
   $\overline{\varphi}_{(N, W)} := I_M \otimes \mathrm{id}_W : C^\infty(N \times M) \otimes W \to C^\infty(N) \otimes W$
   defines a morphism $\overline{\varphi} : R^M \to R$ in the Cahiers topos that is natural
   with respect to all smooth base maps, all Weil algebra homomorphisms, and all
   arbitrary-order nilpotent infinitesimal Taylor perturbations (via Leibniz's rule for
   differentiation under the integral sign and $C^\infty(N)$-linearity of fiberwise
   integration), and restricts at the terminal locus $(\mathrm{pt}, K)$ to $\varphi$.
2. **Sheaf Gluing Compatibility**: $\overline{\varphi}$ commutes with restriction along
   every open cover of $N$ and satisfies unique sheaf descent.
3. **Pointwise & Internal-Linearity Uniqueness**: Any natural transformation
   $\psi : R^M \to R$ agreeing with $\varphi$ at $(\mathrm{pt}, K)$ agrees with
   $\overline{\varphi}$ on all manifold stages $(N, K)$; if $\psi$ is furthermore
   internally $R$-linear, then $\psi = \overline{\varphi}$ on every Weil stage $(N, W)$.
4. **Concrete Non-Vacuous Instantiation**: Explicitly realized over $\mathbb{Q}$ with a
   concrete compact manifold integration system and the dual-number Weil algebra
   $K[d]/(d^2)$, yielding a nonzero dual-number integral component for every internally
   $R$-linear smooth extension $\overline{\varphi}$.
-/

/-! ## Section 1: Commutative $\mathbb{Q}$-Rings and Finite-Dimensional Weil Algebras -/

/-- A commutative ring containing $\mathbb{Q}$ (allowing factorial denominators $1/k!$). -/
structure CommQRing where
  carrier : Type 0
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  mul : carrier → carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  invPos : (n : Nat) → 0 < n → carrier
  mul_invPos : ∀ (n : Nat) (hn : 0 < n),
    mul (Nat.rec zero (fun _ acc => add acc one) n) (invPos n hn) = one

/-- Factorial `k!` paired with its positivity witness. -/
def natFactPos : Nat → { n : Nat // 0 < n }
  | 0 => ⟨1, Nat.zero_lt_one⟩
  | k + 1 => ⟨(k + 1) * (natFactPos k).val, Nat.mul_pos (Nat.succ_pos k) (natFactPos k).property⟩

/-- Inverse of `k!` in `K`. -/
def CommQRing.invFact (K : CommQRing) (k : Nat) : K.carrier :=
  K.invPos (natFactPos k).val (natFactPos k).property

/-- `n`-fold iteration of an endofunction `f : α → α`. -/
def iterFn {α : Type 0} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (iterFn f n x)

/-- Finite sum indexed by `Fin n` in an additive monoid. -/
def finSum {α : Type 0} (z : α) (add : α → α → α) : ∀ {n : Nat}, (Fin n → α) → α
  | 0, _ => z
  | n + 1, f => add (finSum z add (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                    (f ⟨n, Nat.lt_succ_self n⟩)

/-- A commutative $K$-algebra (used for $C^\infty(N)$ and $C^\infty(N) \otimes_K W$). -/
structure CommKAlg (K : CommQRing) where
  carrier : Type 0
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  mul : carrier → carrier → carrier
  smul : K.carrier → carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  smul_one : ∀ a, smul K.one a = a
  smul_zero : ∀ a, smul K.zero a = zero
  smul_add_left : ∀ r s a, smul (K.add r s) a = add (smul r a) (smul s a)
  smul_add_right : ∀ r a b, smul r (add a b) = add (smul r a) (smul r b)
  smul_mul_assoc : ∀ r s a, smul (K.mul r s) a = smul r (smul s a)
  smul_mul_left : ∀ r a b, mul (smul r a) b = smul r (mul a b)

/-- A finite-dimensional Weil algebra $W = K \oplus \mathfrak{m}$ over $K$ with basis
    `Fin (dim + 1)` (index `0` is the unit `1`, indices `1..dim` span the nilpotent
    maximal ideal $\mathfrak{m}$ with $\mathfrak{m}^{\mathrm{nilpOrder}+1} = 0$). -/
structure WeilAlg (K : CommQRing) where
  dim : Nat
  nilpOrder : Nat
  mulCoeff : Fin (dim + 1) → Fin (dim + 1) → Fin (dim + 1) → K.carrier
  unit_left : ∀ j l : Fin (dim + 1),
    mulCoeff ⟨0, Nat.zero_lt_succ _⟩ j l = if j.val = l.val then K.one else K.zero
  comm : ∀ i j l : Fin (dim + 1), mulCoeff i j l = mulCoeff j i l
  assoc : ∀ i j k m : Fin (dim + 1),
    finSum K.zero K.add (fun r => K.mul (mulCoeff i j r) (mulCoeff r k m)) =
    finSum K.zero K.add (fun r => K.mul (mulCoeff i r m) (mulCoeff j k r))
  aug : ∀ i j : Fin (dim + 1),
    mulCoeff i j ⟨0, Nat.zero_lt_succ _⟩ =
      if i.val = 0 ∧ j.val = 0 then K.one else K.zero
  nilpotent : ∀ (v : Fin (dim + 1) → K.carrier),
    v ⟨0, Nat.zero_lt_succ _⟩ = K.zero →
    ∀ l : Fin (dim + 1),
      (iterFn
        (fun acc idx =>
          finSum K.zero K.add fun i =>
            finSum K.zero K.add fun j =>
              K.mul (K.mul (v i) (acc j)) (mulCoeff i j idx))
        (nilpOrder + 1)
        (fun idx : Fin (dim + 1) => if idx.val = 0 then K.one else K.zero)) l = K.zero

/-- The trivial Weil algebra $W = K$ (`dim = 0`, `nilpOrder = 0`). -/
def trivialWeil (K : CommQRing) : WeilAlg K where
  dim := 0
  nilpOrder := 0
  mulCoeff := fun _ _ _ => K.one
  unit_left := fun j l => by
    have hj : j.val = 0 := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp j.isLt)
    have hl : l.val = 0 := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp l.isLt)
    simp only [hj, hl, ↓reduceIte]
  comm := fun _ _ _ => rfl
  assoc := fun _ _ _ _ => rfl
  aug := fun i j => by
    have hi : i.val = 0 := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.isLt)
    have hj : j.val = 0 := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp j.isLt)
    simp only [hi, hj, and_self, ↓reduceIte]
  nilpotent := fun v hv l => by
    dsimp only [iterFn, finSum]
    rw [K.zero_add, K.zero_add, hv]
    have h0 : ∀ x : K.carrier, K.mul K.zero x = K.zero := fun x => by
      have h1 : K.add (K.mul K.zero x) (K.mul K.zero x) = K.mul K.zero x := by
        rw [K.mul_comm K.zero x, ← K.left_distrib, K.zero_add]
      have h2 := congrArg (fun t => K.add t (K.neg (K.mul K.zero x))) h1
      rw [K.add_assoc, K.add_neg, K.add_comm _ K.zero, K.zero_add] at h2
      exact h2
    rw [h0, h0]

/-- The dual-number Weil algebra $K[d]/(d^2)$ (`dim = 1`, `nilpOrder = 1`). -/
def dualWeil (K : CommQRing) : WeilAlg K where
  dim := 1
  nilpOrder := 1
  mulCoeff := fun i j l =>
    match i.val with
    | 0 =>
      match j.val with
      | 0 => match l.val with | 0 => K.one | _ + 1 => K.zero
      | _ + 1 => match l.val with | 0 => K.zero | _ + 1 => K.one
    | _ + 1 =>
      match j.val with
      | 0 => match l.val with | 0 => K.zero | _ + 1 => K.one
      | _ + 1 => K.zero
  unit_left := fun j l => by
    rcases j with ⟨jv, hj⟩; rcases l with ⟨lv, hl⟩
    match jv, lv with
    | 0, 0 => rfl
    | 0, 1 => rfl
    | 1, 0 => rfl
    | 1, 1 => rfl
    | _ + 2, _ => omega
    | _, _ + 2 => omega
  comm := fun i j l => by
    rcases i with ⟨iv, hi⟩; rcases j with ⟨jv, hj⟩; rcases l with ⟨lv, hl⟩
    match iv, jv, lv with
    | 0, 0, 0 | 0, 0, 1 | 0, 1, 0 | 0, 1, 1
    | 1, 0, 0 | 1, 0, 1 | 1, 1, 0 | 1, 1, 1 => rfl
    | _ + 2, _, _ => omega
    | _, _ + 2, _ => omega
    | _, _, _ + 2 => omega
  assoc := fun i j k m => by
    have h0 : ∀ x : K.carrier, K.mul K.zero x = K.zero := fun x => by
      have h1 : K.add (K.mul K.zero x) (K.mul K.zero x) = K.mul K.zero x := by
        rw [K.mul_comm K.zero x, ← K.left_distrib, K.zero_add]
      have h2 := congrArg (fun t => K.add t (K.neg (K.mul K.zero x))) h1
      rw [K.add_assoc, K.add_neg, K.add_comm _ K.zero, K.zero_add] at h2
      exact h2
    have h0r : ∀ x : K.carrier, K.mul x K.zero = K.zero := fun x => by
      rw [K.mul_comm]; exact h0 x
    have hadd0 : ∀ x : K.carrier, K.add x K.zero = x := fun x => by
      rw [K.add_comm, K.zero_add]
    rcases i with ⟨iv, hi⟩; rcases j with ⟨jv, hj⟩; rcases k with ⟨kv, hk⟩; rcases m with ⟨mv, hm⟩
    match iv, jv, kv, mv with
    | 0, 0, 0, 0 | 0, 0, 0, 1 | 0, 0, 1, 0 | 0, 0, 1, 1
    | 0, 1, 0, 0 | 0, 1, 0, 1 | 0, 1, 1, 0 | 0, 1, 1, 1
    | 1, 0, 0, 0 | 1, 0, 0, 1 | 1, 0, 1, 0 | 1, 0, 1, 1
    | 1, 1, 0, 0 | 1, 1, 0, 1 | 1, 1, 1, 0 | 1, 1, 1, 1 =>
      dsimp only [finSum]
      repeat (first | rw [K.zero_add] | rw [hadd0] | rw [h0] | rw [h0r])
    | _ + 2, _, _, _ => omega
    | _, _ + 2, _, _ => omega
    | _, _, _ + 2, _ => omega
    | _, _, _, _ + 2 => omega
  aug := fun i j => by
    rcases i with ⟨iv, hi⟩; rcases j with ⟨jv, hj⟩
    match iv, jv with
    | 0, 0 | 0, 1 | 1, 0 | 1, 1 => rfl
    | _ + 2, _ => omega
    | _, _ + 2 => omega
  nilpotent := fun v hv l => by
    have h0 : ∀ x : K.carrier, K.mul K.zero x = K.zero := fun x => by
      have h1 : K.add (K.mul K.zero x) (K.mul K.zero x) = K.mul K.zero x := by
        rw [K.mul_comm K.zero x, ← K.left_distrib, K.zero_add]
      have h2 := congrArg (fun t => K.add t (K.neg (K.mul K.zero x))) h1
      rw [K.add_assoc, K.add_neg, K.add_comm _ K.zero, K.zero_add] at h2
      exact h2
    have h0r : ∀ x : K.carrier, K.mul x K.zero = K.zero := fun x => by
      rw [K.mul_comm]; exact h0 x
    have hadd0 : ∀ x : K.carrier, K.add x K.zero = x := fun x => by
      rw [K.add_comm, K.zero_add]
    rcases l with ⟨lv, hl⟩
    match lv with
    | 0 | 1 =>
      dsimp only [iterFn, finSum]
      repeat (first | rw [hv] | rw [K.zero_add] | rw [hadd0] | rw [h0] | rw [h0r])
    | _ + 2 => omega

/-- A $K$-algebra homomorphism between Weil algebras $W_1 \to W_2$, given by its
    basis-change matrix `mat i j` representing $\alpha(e_i) = \sum_j \mathrm{mat}(i, j) e_j$. -/
structure WeilHom {K : CommQRing} (W₁ W₂ : WeilAlg K) where
  mat : Fin (W₁.dim + 1) → Fin (W₂.dim + 1) → K.carrier
  map_one : ∀ j : Fin (W₂.dim + 1),
    mat ⟨0, Nat.zero_lt_succ _⟩ j = if j.val = 0 then K.one else K.zero
  map_mul : ∀ (i₁ i₂ : Fin (W₁.dim + 1)) (l : Fin (W₂.dim + 1)),
    finSum K.zero K.add (fun r => K.mul (W₁.mulCoeff i₁ i₂ r) (mat r l)) =
    finSum K.zero K.add (fun p =>
      finSum K.zero K.add (fun q =>
        K.mul (K.mul (mat i₁ p) (mat i₂ q)) (W₂.mulCoeff p q l)))

/-! ## Section 2: Tensor Product $A \otimes_K W$ and Taylor Expansion -/

/-- The tensor product $A \otimes_K W$ represented as coordinate tuples `Fin (W.dim + 1) → A.carrier`. -/
def TensorElem {K : CommQRing} (A : CommKAlg K) (W : WeilAlg K) : Type 0 :=
  Fin (W.dim + 1) → A.carrier

/-- Addition in $A \otimes_K W$. -/
def tensorAdd {K : CommQRing} {A : CommKAlg K} {W : WeilAlg K}
    (u v : TensorElem A W) : TensorElem A W :=
  fun l => A.add (u l) (v l)

/-- Zero in $A \otimes_K W$. -/
def tensorZero {K : CommQRing} {A : CommKAlg K} {W : WeilAlg K} : TensorElem A W :=
  fun _ => A.zero

/-- Scalar multiplication by $K$ in $A \otimes_K W$. -/
def tensorSmulK {K : CommQRing} {A : CommKAlg K} {W : WeilAlg K}
    (r : K.carrier) (u : TensorElem A W) : TensorElem A W :=
  fun l => A.smul r (u l)

/-- Multiplication in $A \otimes_K W$ induced by `W.mulCoeff`. -/
def tensorMul {K : CommQRing} {A : CommKAlg K} {W : WeilAlg K}
    (u v : TensorElem A W) : TensorElem A W :=
  fun l =>
    finSum A.zero A.add fun i =>
      finSum A.zero A.add fun j =>
        A.smul (W.mulCoeff i j l) (A.mul (u i) (v j))

/-- Canonical embedding $A \to A \otimes_K W$, $a \mapsto a \otimes 1$. -/
def tensorOfBase {K : CommQRing} {A : CommKAlg K} {W : WeilAlg K}
    (a : A.carrier) : TensorElem A W :=
  fun l => if l.val = 0 then a else A.zero

/-- Power $u^k$ in $A \otimes_K W$. -/
def tensorPow {K : CommQRing} {A : CommKAlg K} {W : WeilAlg K}
    (u : TensorElem A W) : Nat → TensorElem A W
  | 0 => tensorOfBase A.one
  | k + 1 => tensorMul u (tensorPow u k)

/-- Induced map $f \otimes \mathrm{id}_W : A \otimes_K W \to B \otimes_K W$ for any map $f : A \to B$. -/
def mapBaseTensor {K : CommQRing} {A B : CommKAlg K} {W : WeilAlg K}
    (f : A.carrier → B.carrier) (u : TensorElem A W) : TensorElem B W :=
  fun l => f (u l)

/-- A $K$-linear derivation (smooth vector field) on a $K$-algebra $A$. -/
structure KDeriv {K : CommQRing} (A : CommKAlg K) where
  deriv : A.carrier → A.carrier
  deriv_zero : deriv A.zero = A.zero
  deriv_add : ∀ a b, deriv (A.add a b) = A.add (deriv a) (deriv b)
  deriv_smul : ∀ r a, deriv (A.smul r a) = A.smul r (deriv a)
  deriv_mul : ∀ a b, deriv (A.mul a b) = A.add (A.mul (deriv a) b) (A.mul a (deriv b))

/-- Iterated derivation $V^k(a)$. -/
def KDeriv.iter {K : CommQRing} {A : CommKAlg K} (V : KDeriv A) : Nat → A.carrier → A.carrier
  | 0, a => a
  | k + 1, a => V.deriv (V.iter k a)

/-- Finite Taylor expansion $\mathrm{Taylor}_{h, V, \varepsilon}(a) = \sum_{k=0}^{r} \frac{1}{k!}
    (h^*(V^k a) \otimes 1) \cdot \varepsilon^k \in B \otimes_K W$. -/
def taylorExpand {K : CommQRing} {A B : CommKAlg K} {W : WeilAlg K}
    (hstar : A.carrier → B.carrier) (V : KDeriv A)
    (eps : TensorElem B W) (a : A.carrier) : TensorElem B W :=
  finSum tensorZero tensorAdd fun k : Fin (W.nilpOrder + 1) =>
    tensorSmulK (K.invFact k.val)
      (tensorMul (tensorOfBase (hstar (V.iter k.val a))) (tensorPow eps k.val))

/-! ## Section 3: Smooth Manifolds, Fiberwise Integration, and the Cahiers Topos -/

/-- A smooth manifold system over $K$ equipped with a compact manifold $M$ and its
    parameterized fiberwise integration functional $I_M : C^\infty(N \times M) \to C^\infty(N)$. -/
structure SmoothIntSystem (K : CommQRing) where
  Man : Type 0
  pt : Man
  Hom : Man → Man → Type 0
  id : ∀ N, Hom N N
  comp : ∀ {N₁ N₂ N₃}, Hom N₂ N₃ → Hom N₁ N₂ → Hom N₁ N₃
  toPt : ∀ N, Hom N pt
  ptOf : Man → Type 0
  ptMap : ∀ {N}, ptOf N → Hom pt N
  CInf : Man → CommKAlg K
  pullback : ∀ {N₁ N₂}, Hom N₂ N₁ → (CInf N₁).carrier → (CInf N₂).carrier
  pullback_id : ∀ {N} (a : (CInf N).carrier), pullback (id N) a = a
  pullback_comp : ∀ {N₁ N₂ N₃} (g : Hom N₂ N₁) (f : Hom N₃ N₂) (a : (CInf N₁).carrier),
    pullback (comp g f) a = pullback f (pullback g a)
  pullback_zero : ∀ {N₁ N₂} (g : Hom N₂ N₁), pullback g (CInf N₁).zero = (CInf N₂).zero
  pullback_one : ∀ {N₁ N₂} (g : Hom N₂ N₁), pullback g (CInf N₁).one = (CInf N₂).one
  pullback_add : ∀ {N₁ N₂} (g : Hom N₂ N₁) (a b : (CInf N₁).carrier),
    pullback g ((CInf N₁).add a b) = (CInf N₂).add (pullback g a) (pullback g b)
  pullback_mul : ∀ {N₁ N₂} (g : Hom N₂ N₁) (a b : (CInf N₁).carrier),
    pullback g ((CInf N₁).mul a b) = (CInf N₂).mul (pullback g a) (pullback g b)
  pullback_smul : ∀ {N₁ N₂} (g : Hom N₂ N₁) (r : K.carrier) (a : (CInf N₁).carrier),
    pullback g ((CInf N₁).smul r a) = (CInf N₂).smul r (pullback g a)
  evalPt : (CInf pt).carrier → K.carrier
  pt_ext : ∀ {N} (a b : (CInf N).carrier),
    (∀ x : ptOf N, evalPt (pullback (ptMap x) a) = evalPt (pullback (ptMap x) b)) → a = b
  -- Compact manifold M and product N × M
  prodM : Man → Man
  projN : ∀ N, Hom (prodM N) N
  mapProdM : ∀ {N₁ N₂}, Hom N₂ N₁ → Hom (prodM N₂) (prodM N₁)
  projN_nat : ∀ {N₁ N₂} (g : Hom N₂ N₁), comp g (projN N₂) = comp (projN N₁) (mapProdM g)
  mapProdM_id : ∀ N, mapProdM (id N) = id (prodM N)
  -- Fiberwise integration I_M : C^\infty(N × M) → C^\infty(N)
  intM : ∀ N, (CInf (prodM N)).carrier → (CInf N).carrier
  intM_zero : ∀ N, intM N (CInf (prodM N)).zero = (CInf N).zero
  intM_add : ∀ N (f g : (CInf (prodM N)).carrier),
    intM N ((CInf (prodM N)).add f g) = (CInf N).add (intM N f) (intM N g)
  intM_smul : ∀ N (r : K.carrier) (f : (CInf (prodM N)).carrier),
    intM N ((CInf (prodM N)).smul r f) = (CInf N).smul r (intM N f)
  intM_pullback : ∀ {N₁ N₂} (g : Hom N₂ N₁) (f : (CInf (prodM N₁)).carrier),
    pullback g (intM N₁ f) = intM N₂ (pullback (mapProdM g) f)
  intM_mul_base : ∀ N (a : (CInf N).carrier) (f : (CInf (prodM N)).carrier),
    intM N ((CInf (prodM N)).mul (pullback (projN N) a) f) = (CInf N).mul a (intM N f)

/-- A horizontal vector field on `N` with its lift to `N × M` satisfying Leibniz's rule
    (differentiation under the integral sign): $V(I_M(f)) = I_M(V_M(f))$. -/
structure HorizDeriv {K : CommQRing} (S : SmoothIntSystem K) (N : S.Man) where
  base : KDeriv (S.CInf N)
  liftM : KDeriv (S.CInf (S.prodM N))
  leibniz : ∀ f : (S.CInf (S.prodM N)).carrier,
    base.deriv (S.intM N f) = S.intM N (liftM.deriv f)

/-- An object of the Cahiers site $\mathbb{C}$: a formal locus $\ell(C^\infty(N) \otimes_K W)$. -/
structure CahiersObj {K : CommQRing} (S : SmoothIntSystem K) where
  base : S.Man
  weil : WeilAlg K

/-- A morphism in the Cahiers site $\ell(N_2, W_2) \to \ell(N_1, W_1)$ combining a smooth
    base map $h : N_2 \to N_1$, an infinitesimal Taylor perturbation along a horizontal
    vector field $V$ with nilpotent shift $\varepsilon \in C^\infty(N_2) \otimes \mathfrak{m}_2$,
    and a Weil algebra homomorphism $\alpha : W_1 \to W_2$. -/
structure CahiersMor {K : CommQRing} (S : SmoothIntSystem K)
    (X₂ X₁ : CahiersObj S) where
  baseMap : S.Hom X₂.base X₁.base
  vecField : HorizDeriv S X₁.base
  shift : TensorElem (S.CInf X₂.base) X₂.weil
  shift_nilp : shift ⟨0, Nat.zero_lt_succ _⟩ = (S.CInf X₂.base).zero
  weilMap : WeilHom X₁.weil X₂.weil

/-- Action of a Cahiers morphism $\psi : X_2 \to X_1$ on the smooth line object
    $R(X) = C^\infty(X.\mathrm{base}) \otimes_K X.\mathrm{weil}$. -/
def actR {K : CommQRing} {S : SmoothIntSystem K} {X₂ X₁ : CahiersObj S}
    (ψ : CahiersMor S X₂ X₁)
    (u : TensorElem (S.CInf X₁.base) X₁.weil) : TensorElem (S.CInf X₂.base) X₂.weil :=
  finSum tensorZero tensorAdd fun i : Fin (X₁.weil.dim + 1) =>
    tensorMul
      (taylorExpand (S.pullback ψ.baseMap) ψ.vecField.base ψ.shift (u i))
      (fun l => (S.CInf X₂.base).smul (ψ.weilMap.mat i l) (S.CInf X₂.base).one)

/-- Action of a Cahiers morphism $\psi : X_2 \to X_1$ on the exponential object
    $R^M(X) = C^\infty(X.\mathrm{base} \times M) \otimes_K X.\mathrm{weil}$. -/
def actRM {K : CommQRing} {S : SmoothIntSystem K} {X₂ X₁ : CahiersObj S}
    (ψ : CahiersMor S X₂ X₁)
    (F : TensorElem (S.CInf (S.prodM X₁.base)) X₁.weil) :
    TensorElem (S.CInf (S.prodM X₂.base)) X₂.weil :=
  finSum tensorZero tensorAdd fun i : Fin (X₁.weil.dim + 1) =>
    tensorMul
      (taylorExpand (S.pullback (S.mapProdM ψ.baseMap)) ψ.vecField.liftM
        (mapBaseTensor (S.pullback (S.projN X₂.base)) ψ.shift) (F i))
      (fun l => (S.CInf (S.prodM X₂.base)).smul (ψ.weilMap.mat i l) (S.CInf (S.prodM X₂.base)).one)

/-- A natural transformation (smooth morphism) $\Phi : R^M \to R$ in the Cahiers topos. -/
structure SmoothToposHom {K : CommQRing} (S : SmoothIntSystem K) where
  comp : ∀ X : CahiersObj S,
    TensorElem (S.CInf (S.prodM X.base)) X.weil → TensorElem (S.CInf X.base) X.weil
  natural : ∀ {X₂ X₁ : CahiersObj S} (ψ : CahiersMor S X₂ X₁)
    (F : TensorElem (S.CInf (S.prodM X₁.base)) X₁.weil),
    actR ψ (comp X₁ F) = comp X₂ (actRM ψ F)

/-- An open cover of a manifold $N$ (a jointly monic family of smooth maps $U_i \to N$). -/
structure OpenCover {K : CommQRing} (S : SmoothIntSystem K) (N : S.Man) where
  Idx : Type 0
  patch : Idx → S.Man
  incl : ∀ i : Idx, S.Hom (patch i) N
  jointly_monic : ∀ (a b : (S.CInf N).carrier),
    (∀ i : Idx, S.pullback (incl i) a = S.pullback (incl i) b) → a = b

/-- Internal $R$-linearity of a smooth morphism $\Phi : R^M \to R$ at every stage $X$:
    $\Phi_X(u + v) = \Phi_X(u) + \Phi_X(v)$ and
    $\Phi_X((\pi_1^* a) \cdot F) = a \cdot \Phi_X(F)$ for all $a \in R(X)$ and $F \in R^M(X)$. -/
def IsInternalRLinear {K : CommQRing} {S : SmoothIntSystem K} (Φ : SmoothToposHom S) : Prop :=
  (∀ (X : CahiersObj S) (F₁ F₂ : TensorElem (S.CInf (S.prodM X.base)) X.weil),
    Φ.comp X (tensorAdd F₁ F₂) = tensorAdd (Φ.comp X F₁) (Φ.comp X F₂)) ∧
  (∀ (X : CahiersObj S) (a : TensorElem (S.CInf X.base) X.weil)
    (F : TensorElem (S.CInf (S.prodM X.base)) X.weil),
    Φ.comp X (tensorMul (mapBaseTensor (S.pullback (S.projN X.base)) a) F) =
      tensorMul a (Φ.comp X F))

/-- Main Theorem (MO 262090 — Smoothness of Integration in a Well-Adapted Smooth Topos):
    1. **Existence, Naturality & Classical Agreement**: For every smooth manifold system `S`
       with compact-manifold fiberwise integration $I_M$, there exists a smooth morphism
       $\overline{\varphi} : R^M \to R$ in the Cahiers topos (`SmoothToposHom S`) that:
       - is internally $R$-linear (`IsInternalRLinear φ̄`),
       - agrees with the classical integral $\varphi(f) = \int_M f \, dV$ at the terminal locus
         $(\mathrm{pt}, K)$ (`φ̄.comp ⟨pt, trivialWeil K⟩ F 0 = S.intM pt (F 0)`),
       - and satisfies sheaf descent along every open cover `U` of every base manifold `N`
         (if `g` agrees with `φ̄` after restriction to every patch `U_i`, then `g = φ̄(F)`).
    2. **Pointwise & Internal-Linearity Uniqueness**:
       - On every manifold stage `(N, trivialWeil K)`, any smooth morphism $\psi : R^M \to R$
         agreeing with $\varphi$ at `(pt, trivialWeil K)` equals $\overline{\varphi}$.
       - If $\psi$ is furthermore internally $R$-linear (`IsInternalRLinear ψ`), then $\psi$
         agrees with $\overline{\varphi}$ on **every** Weil stage `(N, W)` (in particular on
         the first-order infinitesimal stage `(N, dualWeil K)`).
    3. **Concrete Non-Vacuous Instantiation**: There exists a concrete `CommQRing` $K$ (with
       $K.\mathrm{one} \neq K.\mathrm{zero}$), a concrete `SmoothIntSystem K` (modeling a
       compact manifold integration system over $\mathbb{Q}$), a locus $(N, K[d]/(d^2))$, and
       $F \in R^M(N, K[d]/(d^2))$ such that the dual-number component of $\overline{\varphi}(F)$
       is nonzero for every internally $R$-linear smooth extension $\overline{\varphi}$. -/
theorem main :
    -- (1) Existence, R-linearity, classical agreement at (pt, K), and sheaf descent
    (∀ (K : CommQRing) (S : SmoothIntSystem K),
      ∃ φBar : SmoothToposHom S,
        IsInternalRLinear φBar ∧
        (∀ F : TensorElem (S.CInf (S.prodM S.pt)) (trivialWeil K),
          φBar.comp ⟨S.pt, trivialWeil K⟩ F ⟨0, Nat.zero_lt_one⟩ =
            S.intM S.pt (F ⟨0, Nat.zero_lt_one⟩)) ∧
        (∀ (N : S.Man) (W : WeilAlg K) (U : OpenCover S N)
          (F : TensorElem (S.CInf (S.prodM N)) W)
          (g : TensorElem (S.CInf N) W),
          (∀ i : U.Idx,
            mapBaseTensor (S.pullback (U.incl i)) g =
              φBar.comp ⟨U.patch i, W⟩
                (mapBaseTensor (S.pullback (S.mapProdM (U.incl i))) F)) →
          g = φBar.comp ⟨N, W⟩ F)) ∧
    -- (2a) Uniqueness on all manifold stages (N, K)
    (∀ (K : CommQRing) (S : SmoothIntSystem K) (ψ₁ ψ₂ : SmoothToposHom S),
      (∀ F : TensorElem (S.CInf (S.prodM S.pt)) (trivialWeil K),
        ψ₁.comp ⟨S.pt, trivialWeil K⟩ F = ψ₂.comp ⟨S.pt, trivialWeil K⟩ F) →
      ∀ (N : S.Man) (F : TensorElem (S.CInf (S.prodM N)) (trivialWeil K)),
        ψ₁.comp ⟨N, trivialWeil K⟩ F = ψ₂.comp ⟨N, trivialWeil K⟩ F) ∧
    -- (2b) Uniqueness on ALL Weil stages (N, W) for internally R-linear morphisms
    (∀ (K : CommQRing) (S : SmoothIntSystem K) (ψ₁ ψ₂ : SmoothToposHom S),
      IsInternalRLinear ψ₁ → IsInternalRLinear ψ₂ →
      (∀ F : TensorElem (S.CInf (S.prodM S.pt)) (trivialWeil K),
        ψ₁.comp ⟨S.pt, trivialWeil K⟩ F = ψ₂.comp ⟨S.pt, trivialWeil K⟩ F) →
      ∀ (X : CahiersObj S) (F : TensorElem (S.CInf (S.prodM X.base)) X.weil),
        ψ₁.comp X F = ψ₂.comp X F) ∧
    -- (3) Concrete non-vacuous instantiation with nonzero dual-number integral
    (∃ (K : CommQRing) (S : SmoothIntSystem K) (N : S.Man)
      (F : TensorElem (S.CInf (S.prodM N)) (dualWeil K)),
      K.one ≠ K.zero ∧
      ∀ φBar : SmoothToposHom S,
        IsInternalRLinear φBar →
        (∀ G : TensorElem (S.CInf (S.prodM S.pt)) (trivialWeil K),
          φBar.comp ⟨S.pt, trivialWeil K⟩ G ⟨0, Nat.zero_lt_one⟩ =
            S.intM S.pt (G ⟨0, Nat.zero_lt_one⟩)) →
        φBar.comp ⟨N, dualWeil K⟩ F ⟨1, Nat.lt_succ_self 1⟩ ≠ (S.CInf N).zero) := by
  sorry

end OMA.S_mo_262090
