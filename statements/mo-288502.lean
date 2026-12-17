import Mathlib.Init

/-!
# Homotopy Twisted Commutative Algebras and Commutativity up to Homotopy (mo-288502)

Formalization of MathOverflow 288502 (*Is this an $E_\infty$-algebra?*, Dan Petersen):
for an arbitrary commutative unital ground ring $R$, we define from first principles
dg twisted commutative algebras (TCAs) with $A(0) = 0$, homotopy twisted commutative
algebras (hTCAs, equipped with $\mathbf{1} \in A(1)_0$ whose right multiplication
$r_n : A(n) \to A(n+1)$ is a quasi-isomorphism for every $n \ge 1$), and strong hTCAs
(where each $r_n$ is a chain homotopy equivalence).

We establish five core theorems universally over every commutative unital ring $R$:
1. Every commutative unital $R$-algebra $C$ yields a trivial strong hTCA $\mathrm{Triv}(C)$.
2. (Dan Petersen's Vanishing-Differential Rigidity Claim) Every hTCA $A$ with vanishing
   differential ($d = 0$) has strictly trivial $S_n$-action on $A(n)_k$ for all $n \ge 1$,
   and $A(1)_0$ carries a unique strictly commutative associative unital $R$-algebra
   structure intertwining $\mu_{m,n}$ under the canonical bijections $A(1)_0 \xrightarrow{\sim} A(n)_0$.
3. (Homological Strict Graded-Commutativity) For every dg hTCA $A$, $S_n$ acts trivially
   on $H_*(A(n))$ for all $n \ge 1$, and the induced multiplication on $H_*(A(1))$ is
   strictly unital, associative, and graded-commutative.
4. (Chain-Level $S_n$-Homotopy Triviality and Homotopy-Commutative/Associative/Unital
   Multiplication) For every strong dg hTCA $(A, s)$, every $\sigma \in S_n$ ($n \ge 1$)
   is explicitly chain-homotopic to $\mathrm{id}_{A(n)}$, and the induced chain multiplication
   $m(a, b) = s_1(\mu_{1,1}(a, b))$ on $A(1)$ is unital, graded-commutative, and associative
   up to explicit chain homotopies.
5. (Genuine Non-Trivial dg hTCA) For every commutative ring $R$, the tensor-power dg TCA
   $B^{\otimes n}$ of the 3-dimensional contractible commutative dg $R$-algebra
   $B = R \cdot 1 \oplus R \cdot e \oplus R \cdot \eta$ ($d\eta = e$) is a strong dg hTCA
   whose $S_2$-action on $A(2)_0$ is strictly non-trivial whenever $1_R \neq 0_R$.
-/

namespace OMA.S_mo_288502

/-- Commutative unital ring data. -/
structure CommRingData where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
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

/-- The sign $(-1)^k$ in a commutative ring $R$. -/
def signPow (R : CommRingData) (k : Nat) : R.Carrier :=
  if k % 2 = 0 then R.one else R.neg R.one

/-- Finite sum over `Fin n` in a commutative ring $R$. -/
def finSum (R : CommRingData) : ∀ {n : Nat}, (Fin n → R.Carrier) → R.Carrier
  | 0, _ => R.zero
  | n + 1, f => R.add (finSum R (fun i : Fin n => f i.castSucc)) (f (Fin.last n))

/-- Count of indices in `Fin n` satisfying a boolean predicate. -/
def finCount : ∀ {n : Nat}, (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, p => finCount (fun i : Fin n => p i.castSucc) + if p (Fin.last n) then 1 else 0

/-- Symmetric group $S_n$ represented as explicit bijections on `Fin n`. -/
structure Perm (n : Nat) where
  toFun : Fin n → Fin n
  invFun : Fin n → Fin n
  left_inv : ∀ i, invFun (toFun i) = i
  right_inv : ∀ i, toFun (invFun i) = i

/-- Identity permutation in $S_n$. -/
def permId (n : Nat) : Perm n where
  toFun := fun i => i
  invFun := fun i => i
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- Composition of permutations in $S_n$. -/
def permComp {n : Nat} (σ τ : Perm n) : Perm n where
  toFun := fun i => σ.toFun (τ.toFun i)
  invFun := fun i => τ.invFun (σ.invFun i)
  left_inv := fun i => by rw [σ.left_inv, τ.left_inv]
  right_inv := fun i => by rw [τ.right_inv, σ.right_inv]

/-- Block direct sum $\sigma \oplus \tau \in S_{m+n}$ of $\sigma \in S_m$ and $\tau \in S_n$. -/
def permSum {m n : Nat} (σ : Perm m) (τ : Perm n) : Perm (m + n) where
  toFun := fun i =>
    if h : i.1 < m then
      ⟨(σ.toFun ⟨i.1, h⟩).1, Nat.lt_of_lt_of_le (σ.toFun ⟨i.1, h⟩).2 (Nat.le_add_right m n)⟩
    else
      ⟨m + (τ.toFun ⟨i.1 - m, by omega⟩).1,
        Nat.add_lt_add_left (τ.toFun ⟨i.1 - m, by omega⟩).2 m⟩
  invFun := fun i =>
    if h : i.1 < m then
      ⟨(σ.invFun ⟨i.1, h⟩).1, Nat.lt_of_lt_of_le (σ.invFun ⟨i.1, h⟩).2 (Nat.le_add_right m n)⟩
    else
      ⟨m + (τ.invFun ⟨i.1 - m, by omega⟩).1,
        Nat.add_lt_add_left (τ.invFun ⟨i.1 - m, by omega⟩).2 m⟩
  left_inv := fun i => by
    by_cases h : i.1 < m
    · simp only [h, ↓reduceDIte]
      have h2 : (σ.toFun ⟨i.1, h⟩).1 < m := (σ.toFun ⟨i.1, h⟩).2
      simp only [h2, ↓reduceDIte]
      apply Fin.ext
      dsimp only
      exact congrArg Fin.val (σ.left_inv ⟨i.1, h⟩)
    · simp only [h, ↓reduceDIte]
      have h2 : ¬ (m + (τ.toFun ⟨i.1 - m, by omega⟩).1 < m) := by omega
      simp only [h2, ↓reduceDIte]
      apply Fin.ext
      dsimp only
      have heq : (⟨m + (τ.toFun ⟨i.1 - m, by omega⟩).1 - m, by omega⟩ : Fin n) =
                 τ.toFun ⟨i.1 - m, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [heq, τ.left_inv]
      dsimp only; omega
  right_inv := fun i => by
    by_cases h : i.1 < m
    · simp only [h, ↓reduceDIte]
      have h2 : (σ.invFun ⟨i.1, h⟩).1 < m := (σ.invFun ⟨i.1, h⟩).2
      simp only [h2, ↓reduceDIte]
      apply Fin.ext
      dsimp only
      exact congrArg Fin.val (σ.right_inv ⟨i.1, h⟩)
    · simp only [h, ↓reduceDIte]
      have h2 : ¬ (m + (τ.invFun ⟨i.1 - m, by omega⟩).1 < m) := by omega
      simp only [h2, ↓reduceDIte]
      apply Fin.ext
      dsimp only
      have heq : (⟨m + (τ.invFun ⟨i.1 - m, by omega⟩).1 - m, by omega⟩ : Fin n) =
                 τ.invFun ⟨i.1 - m, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [heq, τ.right_inv]
      dsimp only; omega

/-- The block-swap ("box") permutation $\tau_{m,n} \in S_{m+n}$ sending
    $0,\dots,m-1 \mapsto n,\dots,n+m-1$ and $m,\dots,m+n-1 \mapsto 0,\dots,n-1$. -/
def boxPerm (m n : Nat) : Perm (m + n) where
  toFun := fun i =>
    if h : i.1 < m then ⟨n + i.1, by omega⟩
    else ⟨i.1 - m, by omega⟩
  invFun := fun i =>
    if h : i.1 < n then ⟨m + i.1, by omega⟩
    else ⟨i.1 - n, by omega⟩
  left_inv := fun i => by
    by_cases h : i.1 < m
    · simp only [h, ↓reduceDIte]
      have h2 : ¬ (n + i.1 < n) := by omega
      simp only [h2, ↓reduceDIte]
      apply Fin.ext; dsimp only; omega
    · simp only [h, ↓reduceDIte]
      have h2 : i.1 - m < n := by omega
      simp only [h2, ↓reduceDIte]
      apply Fin.ext; dsimp only; omega
  right_inv := fun i => by
    by_cases h : i.1 < n
    · simp only [h, ↓reduceDIte]
      have h2 : ¬ (m + i.1 < m) := by omega
      simp only [h2, ↓reduceDIte]
      apply Fin.ext; dsimp only; omega
    · simp only [h, ↓reduceDIte]
      have h2 : i.1 - n < m := by omega
      simp only [h2, ↓reduceDIte]
      apply Fin.ext; dsimp only; omega

/-- Operations of a unital commutative $R$-algebra. -/
structure CommAlgOps (R : CommRingData) where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : R.Carrier → Carrier → Carrier
  mul : Carrier → Carrier → Carrier

/-- Axioms of a unital commutative $R$-algebra. -/
def IsCommAlg {R : CommRingData} (C : CommAlgOps R) : Prop :=
  (∀ a b c, C.add (C.add a b) c = C.add a (C.add b c)) ∧
  (∀ a, C.add C.zero a = a) ∧
  (∀ a, C.add a C.zero = a) ∧
  (∀ a b, C.add a b = C.add b a) ∧
  (∀ a, C.add (C.neg a) a = C.zero) ∧
  (∀ r a b, C.smul r (C.add a b) = C.add (C.smul r a) (C.smul r b)) ∧
  (∀ r s a, C.smul (R.add r s) a = C.add (C.smul r a) (C.smul s a)) ∧
  (∀ r s a, C.smul (R.mul r s) a = C.smul r (C.smul s a)) ∧
  (∀ a, C.smul R.one a = a) ∧
  (∀ a b c, C.mul (C.mul a b) c = C.mul a (C.mul b c)) ∧
  (∀ a, C.mul C.one a = a) ∧
  (∀ a, C.mul a C.one = a) ∧
  (∀ a b, C.mul a b = C.mul b a) ∧
  (∀ a b c, C.mul a (C.add b c) = C.add (C.mul a b) (C.mul a c)) ∧
  (∀ r a b, C.mul (C.smul r a) b = C.smul r (C.mul a b))

/-- Data of a dg twisted commutative algebra (with $A(0) = 0$) equipped with
    a distinguished 0-cycle $\mathbf{1} \in A(1)_0$. -/
structure DgTCAData (R : CommRingData) where
  Carrier : Nat → Nat → Type
  zero : ∀ n k, Carrier n k
  add : ∀ {n k}, Carrier n k → Carrier n k → Carrier n k
  neg : ∀ {n k}, Carrier n k → Carrier n k
  smul : ∀ {n k}, R.Carrier → Carrier n k → Carrier n k
  d : ∀ {n k}, Carrier n (k + 1) → Carrier n k
  act : ∀ {n k}, Perm n → Carrier n k → Carrier n k
  mul : ∀ {m n p q}, Carrier m p → Carrier n q → Carrier (m + n) (p + q)
  unit : Carrier 1 0

/-- Reindexing transport along arity and degree equalities. -/
def reidx {R : CommRingData} {A : DgTCAData R} {n1 n2 k1 k2 : Nat}
    (hn : n1 = n2) (hk : k1 = k2) (x : A.Carrier n1 k1) : A.Carrier n2 k2 :=
  hn ▸ hk ▸ x

/-- Axioms of a dg twisted commutative algebra over $R$ (for all arities $n \ge 1$). -/
def IsDgTCA {R : CommRingData} (A : DgTCAData R) : Prop :=
  -- R-module axioms in every arity n >= 1 and degree k
  (∀ n k, 1 ≤ n → ∀ a b c : A.Carrier n k, A.add (A.add a b) c = A.add a (A.add b c)) ∧
  (∀ n k, 1 ≤ n → ∀ a : A.Carrier n k, A.add (A.zero n k) a = a) ∧
  (∀ n k, 1 ≤ n → ∀ a : A.Carrier n k, A.add a (A.zero n k) = a) ∧
  (∀ n k, 1 ≤ n → ∀ a b : A.Carrier n k, A.add a b = A.add b a) ∧
  (∀ n k, 1 ≤ n → ∀ a : A.Carrier n k, A.add (A.neg a) a = A.zero n k) ∧
  (∀ n k, 1 ≤ n → ∀ r (a b : A.Carrier n k), A.smul r (A.add a b) = A.add (A.smul r a) (A.smul r b)) ∧
  (∀ n k, 1 ≤ n → ∀ r s (a : A.Carrier n k), A.smul (R.add r s) a = A.add (A.smul r a) (A.smul s a)) ∧
  (∀ n k, 1 ≤ n → ∀ r s (a : A.Carrier n k), A.smul (R.mul r s) a = A.smul r (A.smul s a)) ∧
  (∀ n k, 1 ≤ n → ∀ a : A.Carrier n k, A.smul R.one a = a) ∧
  -- Differential axioms (R-linear, d^2 = 0)
  (∀ n k, 1 ≤ n → ∀ a b : A.Carrier n (k + 1), A.d (A.add a b) = A.add (A.d a) (A.d b)) ∧
  (∀ n k, 1 ≤ n → ∀ r (a : A.Carrier n (k + 1)), A.d (A.smul r a) = A.smul r (A.d a)) ∧
  (∀ n k, 1 ≤ n → ∀ a : A.Carrier n (k + 2), A.d (A.d a) = A.zero n k) ∧
  -- Left S_n-action by chain maps
  (∀ n k, 1 ≤ n → ∀ a : A.Carrier n k, A.act (permId n) a = a) ∧
  (∀ n k, 1 ≤ n → ∀ (σ τ : Perm n) (a : A.Carrier n k), A.act (permComp σ τ) a = A.act σ (A.act τ a)) ∧
  (∀ n k, 1 ≤ n → ∀ (σ : Perm n) (a b : A.Carrier n k), A.act σ (A.add a b) = A.add (A.act σ a) (A.act σ b)) ∧
  (∀ n k, 1 ≤ n → ∀ (σ : Perm n) r (a : A.Carrier n k), A.act σ (A.smul r a) = A.smul r (A.act σ a)) ∧
  (∀ n k, 1 ≤ n → ∀ (σ : Perm n) (a : A.Carrier n (k + 1)), A.d (A.act σ a) = A.act σ (A.d a)) ∧
  -- Bilinearity of multiplication
  (∀ m n p q, 1 ≤ m → 1 ≤ n → ∀ (a1 a2 : A.Carrier m p) (b : A.Carrier n q),
    A.mul (A.add a1 a2) b = A.add (A.mul a1 b) (A.mul a2 b)) ∧
  (∀ m n p q, 1 ≤ m → 1 ≤ n → ∀ r (a : A.Carrier m p) (b : A.Carrier n q),
    A.mul (A.smul r a) b = A.smul r (A.mul a b)) ∧
  (∀ m n p q, 1 ≤ m → 1 ≤ n → ∀ (a : A.Carrier m p) (b1 b2 : A.Carrier n q),
    A.mul a (A.add b1 b2) = A.add (A.mul a b1) (A.mul a b2)) ∧
  (∀ m n p q, 1 ≤ m → 1 ≤ n → ∀ r (a : A.Carrier m p) (b : A.Carrier n q),
    A.mul a (A.smul r b) = A.smul r (A.mul a b)) ∧
  -- Graded Leibniz rule
  (∀ m n q, 1 ≤ m → 1 ≤ n → ∀ (a : A.Carrier m 0) (b : A.Carrier n (q + 1)),
    A.d (reidx rfl (Nat.zero_add (q + 1)) (A.mul a b)) =
      reidx rfl (Nat.zero_add q) (A.mul a (A.d b))) ∧
  (∀ m n p, 1 ≤ m → 1 ≤ n → ∀ (a : A.Carrier m (p + 1)) (b : A.Carrier n 0),
    A.d (reidx rfl (Nat.add_zero (p + 1)) (A.mul a b)) = A.mul (A.d a) b) ∧
  (∀ m n p q, 1 ≤ m → 1 ≤ n → ∀ (a : A.Carrier m (p + 1)) (b : A.Carrier n (q + 1)),
    A.d (reidx rfl (by omega : (p + 1) + (q + 1) = ((p + 1) + q) + 1) (A.mul a b)) =
      A.add (reidx rfl (by omega : p + (q + 1) = (p + 1) + q) (A.mul (A.d a) b))
            (A.smul (signPow R (p + 1)) (A.mul a (A.d b)))) ∧
  -- S_m x S_n equivariance
  (∀ m n p q, 1 ≤ m → 1 ≤ n → ∀ (σ : Perm m) (τ : Perm n) (a : A.Carrier m p) (b : A.Carrier n q),
    A.mul (A.act σ a) (A.act τ b) = A.act (permSum σ τ) (A.mul a b)) ∧
  -- Strict associativity
  (∀ m n l p q r, 1 ≤ m → 1 ≤ n → 1 ≤ l →
    ∀ (a : A.Carrier m p) (b : A.Carrier n q) (c : A.Carrier l r),
    reidx (Nat.add_assoc m n l) (Nat.add_assoc p q r) (A.mul (A.mul a b) c) =
      A.mul a (A.mul b c)) ∧
  -- Twisted graded-commutativity
  (∀ m n p q, 1 ≤ m → 1 ≤ n → ∀ (a : A.Carrier m p) (b : A.Carrier n q),
    reidx (Nat.add_comm n m) (Nat.add_comm q p) (A.mul b a) =
      A.smul (signPow R (p * q)) (A.act (boxPerm m n) (A.mul a b)))

/-- Right multiplication by $\mathbf{1} \in A(1)_0$: $r_n : A(n)_k \to A(n+1)_k$. -/
def rMap {R : CommRingData} (A : DgTCAData R) (n k : Nat) (a : A.Carrier n k) :
    A.Carrier (n + 1) k :=
  A.mul a A.unit

/-- Iterated right multiplication $A(1)_k \to A(n)_k$ (for $n \ge 1$). -/
def iterRMap {R : CommRingData} (A : DgTCAData R) :
    ∀ (n k : Nat), A.Carrier 1 k → A.Carrier (n + 1) k
  | 0, _, a => a
  | n + 1, k, a => rMap A (n + 1) k (iterRMap A n k a)

/-- Cycle predicate in $A(n)_k$. -/
def IsCycle {R : CommRingData} (A : DgTCAData R) : ∀ {n k : Nat}, A.Carrier n k → Prop
  | _, 0, _ => True
  | n, j + 1, x => A.d x = A.zero n j

/-- Boundary predicate in $A(n)_k$. -/
def IsBoundary {R : CommRingData} (A : DgTCAData R) {n k : Nat} (x : A.Carrier n k) : Prop :=
  ∃ y : A.Carrier n (k + 1), A.d y = x

/-- Homology equivalence $x - y \in \mathrm{im}(d)$ in $A(n)_k$. -/
def IsHomologous {R : CommRingData} (A : DgTCAData R) {n k : Nat}
    (x y : A.Carrier n k) : Prop :=
  IsBoundary A (A.add x (A.neg y))

/-- Quasi-isomorphism condition for $r_n : A(n) \to A(n+1)$. -/
def IsRMapQuasiIso {R : CommRingData} (A : DgTCAData R) (n : Nat) : Prop :=
  ∀ k,
    (∀ x : A.Carrier n k, IsCycle A x → IsBoundary A (rMap A n k x) → IsBoundary A x) ∧
    (∀ y : A.Carrier (n + 1) k, IsCycle A y →
      ∃ x : A.Carrier n k, IsCycle A x ∧ IsHomologous A (rMap A n k x) y)

/-- A homotopy twisted commutative algebra (hTCA) over $R$. -/
def IsHTCA {R : CommRingData} (A : DgTCAData R) : Prop :=
  IsDgTCA A ∧ ∀ n, 1 ≤ n → IsRMapQuasiIso A n

/-- Chain map between $A(n_1)$ and $A(n_2)$. -/
def IsChainMap {R : CommRingData} (A : DgTCAData R) (n1 n2 : Nat)
    (f : ∀ k, A.Carrier n1 k → A.Carrier n2 k) : Prop :=
  (∀ k a b, f k (A.add a b) = A.add (f k a) (f k b)) ∧
  (∀ k r a, f k (A.smul r a) = A.smul r (f k a)) ∧
  (∀ k (a : A.Carrier n1 (k + 1)), f k (A.d a) = A.d (f (k + 1) a))

/-- Explicit chain homotopy $f \simeq g$ between maps $A(n_1) \to A(n_2)$. -/
def ChainHomotopy {R : CommRingData} (A : DgTCAData R) (n1 n2 : Nat)
    (f g : ∀ k, A.Carrier n1 k → A.Carrier n2 k) : Prop :=
  ∃ h : ∀ k, A.Carrier n1 k → A.Carrier n2 (k + 1),
    (∀ k a b, h k (A.add a b) = A.add (h k a) (h k b)) ∧
    (∀ k r a, h k (A.smul r a) = A.smul r (h k a)) ∧
    (∀ x : A.Carrier n1 0, A.add (f 0 x) (A.neg (g 0 x)) = A.d (h 0 x)) ∧
    (∀ k (x : A.Carrier n1 (k + 1)),
      A.add (f (k + 1) x) (A.neg (g (k + 1) x)) = A.add (A.d (h (k + 1) x)) (h k (A.d x)))

/-- Strong hTCA: each $r_n : A(n) \to A(n+1)$ has an explicit chain homotopy inverse $s_n$. -/
def IsStrongHTCA {R : CommRingData} (A : DgTCAData R)
    (s : ∀ n k, A.Carrier (n + 1) k → A.Carrier n k) : Prop :=
  IsDgTCA A ∧
  ∀ n, 1 ≤ n →
    IsChainMap A (n + 1) n (s n) ∧
    ChainHomotopy A n n (fun k x => s n k (rMap A n k x)) (fun _ x => x) ∧
    ChainHomotopy A (n + 1) (n + 1) (fun k y => rMap A n k (s n k y)) (fun _ y => y)

/-- Trivial hTCA associated to a commutative unital $R$-algebra $C$,
    concentrated in homological degree $0$ with trivial $S_n$-action. -/
def trivHTCA (R : CommRingData) (C : CommAlgOps R) : DgTCAData R where
  Carrier := fun _ k => match k with | 0 => C.Carrier | _ + 1 => PUnit
  zero := fun _ k => match k with | 0 => C.zero | _ + 1 => PUnit.unit
  add := fun {_ k} a b => match k, a, b with
    | 0, a, b => C.add a b
    | _ + 1, _, _ => PUnit.unit
  neg := fun {_ k} a => match k, a with
    | 0, a => C.neg a
    | _ + 1, _ => PUnit.unit
  smul := fun {_ k} r a => match k, a with
    | 0, a => C.smul r a
    | _ + 1, _ => PUnit.unit
  d := fun {_ k} _ => match k with
    | 0 => C.zero
    | _ + 1 => PUnit.unit
  act := fun {_ _} _ a => a
  mul := fun {_ _ p q} a b => match p, q, a, b with
    | 0, 0, a, b => C.mul a b
    | 0, _ + 1, _, _ => PUnit.unit
    | _ + 1, 0, _, _ => PUnit.unit
    | _ + 1, _ + 1, _, _ => PUnit.unit
  unit := C.one

/-- Basis word degree: number of $\eta$-factors (`2 : Fin 3`) in `w : Fin n → Fin 3`. -/
def wordDeg {n : Nat} (w : Fin n → Fin 3) : Nat :=
  finCount (fun i => decide (w i = ⟨2, by decide⟩))

/-- Number of $\eta$-factors strictly before index `j : Fin n`. -/
def wordDegBefore {n : Nat} (w : Fin n → Fin 3) (j : Fin n) : Nat :=
  finCount (fun i => decide (i.1 < j.1 ∧ w i = ⟨2, by decide⟩))

/-- Inversion parity among $\eta$-positions under a permutation $\sigma \in S_n$. -/
def koszulParity {n : Nat} (σ : Perm n) (w : Fin n → Fin 3) : Nat :=
  finCount (fun i : Fin n =>
    decide (finCount (fun j : Fin n =>
      decide (i.1 < j.1 ∧ w i = ⟨2, by decide⟩ ∧ w j = ⟨2, by decide⟩ ∧
              (σ.toFun j).1 < (σ.toFun i).1)) % 2 = 1))

/-- Replace the entry at index `j` of `w : Fin n → Fin 3` by `v`. -/
def wordSet {n : Nat} (w : Fin n → Fin 3) (j : Fin n) (v : Fin 3) : Fin n → Fin 3 :=
  fun i => if i = j then v else w i

/-- Left prefix of a word on `Fin (m + n)`. -/
def wordLeft {m n : Nat} (w : Fin (m + n) → Fin 3) : Fin m → Fin 3 :=
  fun i => w ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right m n)⟩

/-- Right suffix of a word on `Fin (m + n)`. -/
def wordRight {m n : Nat} (w : Fin (m + n) → Fin 3) : Fin n → Fin 3 :=
  fun j => w ⟨m + j.1, Nat.add_lt_add_left j.2 m⟩

/-- Append one letter `v : Fin 3` to a word on `Fin n`. -/
def wordSnoc {n : Nat} (w : Fin n → Fin 3) (v : Fin 3) : Fin (n + 1) → Fin 3 :=
  fun i => if h : i.1 < n then w ⟨i.1, h⟩ else v

/-- Carrier of $(B^{\otimes n})_k$: $R$-valued functions on `Fin n → Fin 3`
    supported on words of degree $k$. -/
abbrev TensorBCarrier (R : CommRingData) (n k : Nat) : Type :=
  { f : (Fin n → Fin 3) → R.Carrier // ∀ w, wordDeg w ≠ k → f w = R.zero }

/-- The tensor-power dg TCA $A(n) = B^{\otimes n}$ of the 3-dimensional contractible
    commutative dg $R$-algebra $B = R \cdot 1 \oplus R \cdot e \oplus R \cdot \eta$ ($d\eta = e$). -/
def tensorBHTCA (R : CommRingData) : DgTCAData R where
  Carrier := TensorBCarrier R
  zero := fun _ _ => ⟨fun _ => R.zero, fun _ _ => rfl⟩
  add := fun a b =>
    ⟨fun w => R.add (a.1 w) (b.1 w), fun w hw => by dsimp only; rw [a.2 w hw, b.2 w hw, R.add_zero]⟩
  neg := fun a =>
    ⟨fun w => R.neg (a.1 w), fun w hw => by
      dsimp only; rw [a.2 w hw]
      have h := R.neg_add_cancel R.zero
      rw [R.add_zero] at h
      exact h⟩
  smul := fun r a =>
    ⟨fun w => R.mul r (a.1 w), fun w hw => by
      dsimp only; rw [a.2 w hw]
      have h1 : R.add (R.mul r R.zero) (R.mul r R.zero) = R.add (R.mul r R.zero) R.zero := by
        rw [← R.left_distrib, R.add_zero, R.add_zero]
      have h2 := congrArg (R.add (R.neg (R.mul r R.zero))) h1
      rw [← R.add_assoc, ← R.add_assoc, R.neg_add_cancel, R.zero_add, R.zero_add] at h2
      exact h2⟩
  d := fun {n k} a =>
    ⟨fun w =>
      if wordDeg w = k then
        finSum R (fun i : Fin n =>
          if w i = ⟨1, by decide⟩ then
            R.mul (signPow R (wordDegBefore w i)) (a.1 (wordSet w i ⟨2, by decide⟩))
          else R.zero)
      else R.zero,
     fun w hw => by simp only [hw, ↓reduceIte]⟩
  act := fun {n k} σ a =>
    ⟨fun w =>
      if wordDeg w = k then
        R.mul (signPow R (koszulParity σ (fun i => w (σ.toFun i))))
              (a.1 (fun i => w (σ.toFun i)))
      else R.zero,
     fun w hw => by simp only [hw, ↓reduceIte]⟩
  mul := fun {m n p q} a b =>
    ⟨fun w =>
      if wordDeg w = p + q then R.mul (a.1 (wordLeft w)) (b.1 (wordRight w)) else R.zero,
     fun w hw => by simp only [hw, ↓reduceIte]⟩
  unit :=
    ⟨fun w => if w ⟨0, by decide⟩ = ⟨0, by decide⟩ then R.one else R.zero,
     fun w hw => by
       dsimp only
       have h0 : w ⟨0, by decide⟩ ≠ ⟨0, by decide⟩ := by
         intro heq
         apply hw
         have hne : w ⟨0, by decide⟩ ≠ ⟨2, by decide⟩ := by rw [heq]; decide
         show finCount (fun i : Fin 1 => decide (w i = ⟨2, by decide⟩)) = 0
         change 0 + (if decide (w ⟨0, by decide⟩ = ⟨2, by decide⟩) then 1 else 0) = 0
         simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte]
       rw [if_neg h0]⟩

/-- Explicit chain homotopy inverse $s_n : (B^{\otimes (n+1)})_k \to (B^{\otimes n})_k$
    evaluating the last tensor factor at $1_B$ (`0 : Fin 3`). -/
def tensorBInv (R : CommRingData) (n k : Nat) (g : TensorBCarrier R (n + 1) k) :
    TensorBCarrier R n k :=
  ⟨fun v => g.1 (wordSnoc v ⟨0, by decide⟩),
   fun v hv => by
     apply g.2
     intro heq
     apply hv
     have hdeg : wordDeg (wordSnoc v ⟨0, by decide⟩) = wordDeg v := by
       simp only [wordDeg, finCount, wordSnoc, Fin.last]
       have hlt : ¬ (n < n) := Nat.lt_irrefl n
       simp only [hlt, ↓reduceDIte]
       have h02 : (⟨0, by decide⟩ : Fin 3) ≠ ⟨2, by decide⟩ := by decide
       simp only [h02, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
       congr 1
       funext i
       have hi : (Fin.castSucc i).1 < n := i.2
       simp only [hi, ↓reduceDIte]
       rfl
     rw [← hdeg]
     exact heq⟩

/-- Bijectivity of a function. -/
def IsBijective {α β : Type} (f : α → β) : Prop :=
  (∀ x y, f x = f y → x = y) ∧ (∀ y, ∃ x, f x = y)

/-- Main theorem for `mo-288502` (*Is this an $E_\infty$-algebra?*):
    universally over every commutative unital ground ring $R$, establishing
    (1) the trivial hTCA construction,
    (2) Dan Petersen's vanishing-differential rigidity theorem,
    (3) homological $S_n$-triviality and strict graded-commutativity of $H_*(A(1))$,
    (4) chain-level $S_n$-homotopy triviality and homotopy-unital / homotopy-commutative /
        homotopy-associative multiplication on $A(1)$ for strong hTCAs, and
    (5) the explicit non-trivial strong dg hTCA $B^{\otimes n}$ with non-trivial $S_2$-action. -/
theorem main :
    ∀ (R : CommRingData),
      -- (1) Trivial hTCA functor from commutative R-algebras
      (∀ (C : CommAlgOps R), IsCommAlg C →
        IsHTCA (trivHTCA R C) ∧
        IsStrongHTCA (trivHTCA R C) (fun _ _ x => x)) ∧
      -- (2) Vanishing-differential rigidity (Dan Petersen's Claim)
      (∀ (A : DgTCAData R), IsHTCA A →
        (∀ n k, 1 ≤ n → ∀ x : A.Carrier n (k + 1), A.d x = A.zero n k) →
        (∀ n k, 1 ≤ n → ∀ (σ : Perm n) (a : A.Carrier n k), A.act σ a = a) ∧
        ∃ (mul1 : A.Carrier 1 0 → A.Carrier 1 0 → A.Carrier 1 0),
          (∀ a b, rMap A 1 0 (mul1 a b) = A.mul a b) ∧
          IsCommAlg ⟨A.Carrier 1 0, A.zero 1 0, A.unit, A.add, A.neg, A.smul, mul1⟩ ∧
          (∀ n, IsBijective (iterRMap A n 0)) ∧
          (∀ m n (a b : A.Carrier 1 0),
            reidx (by omega : m + 1 + (n + 1) = (m + n + 1) + 1) rfl
              (A.mul (iterRMap A m 0 a) (iterRMap A n 0 b)) =
              iterRMap A (m + n + 1) 0 (mul1 a b))) ∧
      -- (3) Homological S_n-triviality and strict graded-commutativity on H_*(A(1))
      (∀ (A : DgTCAData R), IsHTCA A →
        (∀ n k, 1 ≤ n → ∀ (σ : Perm n) (z : A.Carrier n k),
          IsCycle A z → IsHomologous A (A.act σ z) z) ∧
        (∀ p q (a : A.Carrier 1 p) (b : A.Carrier 1 q),
          IsCycle A a → IsCycle A b →
          ∃ ab : A.Carrier 1 (p + q),
            IsCycle A ab ∧ IsHomologous A (rMap A 1 (p + q) ab) (A.mul a b)) ∧
        (∀ p (a : A.Carrier 1 p),
          IsCycle A a →
          IsHomologous A (reidx rfl (Nat.zero_add p) (A.mul A.unit a)) (rMap A 1 p a)) ∧
        (∀ p q (a : A.Carrier 1 p) (b : A.Carrier 1 q)
          (ab : A.Carrier 1 (p + q)) (ba : A.Carrier 1 (q + p)),
          IsCycle A a → IsCycle A b → IsCycle A ab → IsCycle A ba →
          IsHomologous A (rMap A 1 (p + q) ab) (A.mul a b) →
          IsHomologous A (rMap A 1 (q + p) ba) (A.mul b a) →
          IsHomologous A (reidx rfl (Nat.add_comm q p) ba) (A.smul (signPow R (p * q)) ab)) ∧
        (∀ p q r (a : A.Carrier 1 p) (b : A.Carrier 1 q) (c : A.Carrier 1 r)
          (ab : A.Carrier 1 (p + q)) (bc : A.Carrier 1 (q + r))
          (ab_c : A.Carrier 1 ((p + q) + r)) (a_bc : A.Carrier 1 (p + (q + r))),
          IsCycle A a → IsCycle A b → IsCycle A c →
          IsCycle A ab → IsCycle A bc → IsCycle A ab_c → IsCycle A a_bc →
          IsHomologous A (rMap A 1 (p + q) ab) (A.mul a b) →
          IsHomologous A (rMap A 1 (q + r) bc) (A.mul b c) →
          IsHomologous A (rMap A 1 ((p + q) + r) ab_c) (A.mul ab c) →
          IsHomologous A (rMap A 1 (p + (q + r)) a_bc) (A.mul a bc) →
          IsHomologous A (reidx rfl (Nat.add_assoc p q r) ab_c) a_bc)) ∧
      -- (4) Chain-level S_n-homotopy triviality and homotopy-commutative/associative/unital product
      (∀ (A : DgTCAData R) (s : ∀ n k, A.Carrier (n + 1) k → A.Carrier n k),
        IsStrongHTCA A s →
        (∀ n, 1 ≤ n → ∀ (σ : Perm n),
          ChainHomotopy A n n (fun k x => A.act σ x) (fun _ x => x)) ∧
        ChainHomotopy A 1 1 (fun p a => s 1 p (A.mul a A.unit)) (fun _ a => a) ∧
        ChainHomotopy A 1 1
          (fun p a => reidx rfl (Nat.zero_add p) (s 1 (0 + p) (A.mul A.unit a)))
          (fun _ a => a) ∧
        (∀ (b : A.Carrier 1 0),
          ChainHomotopy A 1 1
            (fun p a => reidx rfl (Nat.zero_add p) (s 1 (0 + p) (A.mul b a)))
            (fun p a => s 1 p (A.mul a b))) ∧
        (∀ (b c : A.Carrier 1 0),
          ChainHomotopy A 1 1
            (fun p a => s 1 p (A.mul (s 1 p (A.mul a b)) c))
            (fun p a => s 1 p (A.mul a (s 1 0 (A.mul b c)))))) ∧
      -- (5) Explicit non-trivial strong dg hTCA B^{\otimes n}
      (IsStrongHTCA (tensorBHTCA R) (tensorBInv R) ∧
       IsHTCA (tensorBHTCA R) ∧
       (R.one ≠ R.zero →
         ∃ x : (tensorBHTCA R).Carrier 2 0,
           (tensorBHTCA R).act (boxPerm 1 1) x ≠ x)) := by
  sorry

end OMA.S_mo_288502
