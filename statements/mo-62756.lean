import Mathlib.Logic.Equiv.Defs

/-!
# Jacobson–Bourbaki Correspondence (Infinite-Dimensional Topological Version & Applications)

Formalization of MathOverflow 62756: *Jacobson–Bourbaki correspondence*
(`https://mathoverflow.net/questions/62756/jacobson-bourbaki-correspondence`).

The question asks two concrete things about the Jacobson–Bourbaki correspondence:
1. Are there interesting applications beyond the classical finite Galois correspondence
   (such as Jacobson's purely inseparable exponent-1 Galois correspondence via restricted Lie
   algebras of derivations)?
2. Does there exist an infinite-dimensional version exploiting a Krull-type topology
   (the finite / pointwise convergence topology on `End_ℤ(L)`)?

We formalize all four components in a self-contained division-ring framework:
* **Part 1 (Infinite-Dimensional Topological Jacobson–Bourbaki Theorem, Jacobson 1956)**:
  For any division ring `L`, equipping `End_ℤ(L)` with the finite (Krull-type) topology, the
  commutant operators `Φ(K) = End_{K_R}(L)` and `Ψ(A) = {k ∈ L | ∀ f ∈ A, ∀ x, f(xk) = f(x)k}`
  yield an order-reversing bijection between arbitrary sub-division rings `K ⊆ L` (of possibly
  infinite index) and finite-topology-closed unital subrings `A ⊆ End_ℤ(L)` containing left
  multiplications `L_left`.
* **Part 2 (Finite-Dimensional Jacobson–Bourbaki Theorem)**:
  Every finite-dimensional left `L`-subspace `A ⊆ End_ℤ(L)` is automatically closed in the finite
  topology, and `K ↦ Φ(K)` restricts to a dimension-preserving bijection between sub-division rings
  `K ⊆ L` of finite right index `[L : K]_R = n` and unital subrings `A ⊆ End_ℤ(L)` containing
  `L_left` of finite left `L`-dimension `dim_L(A) = n`.
* **Part 3 (Applications: Classical Galois & Purely Inseparable Derivation Galois)**:
  - (3a) **Finite Galois Correspondence (Artin–Dedekind)**: For any finite group `G` of
    automorphisms of a commutative field `L`, `A_G = span_L(G)` has left `L`-dimension `|G|`,
    `Ψ(A_G) = L^G`, `[L : L^G] = |G|`, and `End_{L^G}(L) = span_L(G)`.
  - (3b) **Purely Inseparable Exponent-1 Correspondence (Jacobson 1944)**: For any commutative
    field `L` of characteristic `p ≥ 2` and a derivation `D` satisfying `D^p = c · D`, the field
    of constants `K = ker(D)` satisfies `x^p ∈ K` for all `x ∈ L`; `A_D = span_L{id, D, ..., D^{p-1}}`
    is a unital subring containing `L_left` with `Ψ(A_D) = K`; and when `{id, D, ..., D^{p-1}}`
    is left `L`-independent, `[L : K] = p` and `End_K(L) = A_D`.
* **Part 4 (Non-Degenerate Positive & Negative Witnesses)**:
  - (4a) **Necessity of Finite-Topology Closure**: Existence of an infinite-dimensional field `L`
    and a non-closed unital subring `A ⊆ End_ℤ(L)` containing `L_left` such that
    `A ⊊ Φ(Ψ(A))` (witnessed by `L = 𝔽₂((t))`, `A = L_left + FinRank_{𝔽₂}(L)`, and Frobenius).
  - (4b) **Non-Trivial Finite Galois Witness**: `L = 𝔽₄` with `|G| = 2` and `[L : L^G] = 2`.
  - (4c) **Purely Inseparable Witness Invisible to Classical Galois Theory**: A commutative field
    `L` of characteristic `2` with a derivation `D` (`D² = 0`) such that `[L : ker(D)] = 2`, yet
    every `ker(D)`-automorphism of `L` is the identity.
-/

namespace OMA.S_mo_62756

/-- A division ring (skew field), covering both commutative fields and noncommutative division rings. -/
structure DivRing where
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
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  inv_mul_cancel : ∀ a, a ≠ zero → mul (inv a) a = one

/-- Commutativity predicate on a division ring (making it a field). -/
def IsComm (L : DivRing) : Prop :=
  ∀ a b : L.Carrier, L.mul a b = L.mul b a

/-- Natural-number scalar multiplication `n · x` in `L`. -/
def natMul (L : DivRing) : Nat → L.Carrier → L.Carrier
  | 0, _ => L.zero
  | n + 1, x => L.add (natMul L n x) x

/-- Natural-number power `x ^ n` in `L`. -/
def ringPow (L : DivRing) (x : L.Carrier) : Nat → L.Carrier
  | 0 => L.one
  | n + 1 => L.mul (ringPow L x n) x

/-- A sub-division ring `K ⊆ L`. -/
structure SubDivRing (L : DivRing) where
  mem : L.Carrier → Prop
  zero_mem : mem L.zero
  one_mem : mem L.one
  add_mem : ∀ {a b}, mem a → mem b → mem (L.add a b)
  neg_mem : ∀ {a}, mem a → mem (L.neg a)
  mul_mem : ∀ {a b}, mem a → mem b → mem (L.mul a b)
  inv_mem : ∀ {a}, mem a → a ≠ L.zero → mem (L.inv a)

/-- Additive endomorphisms `End_ℤ(L)` of the additive group `(L, +)`. -/
structure AddEnd (L : DivRing) where
  toFun : L.Carrier → L.Carrier
  map_add : ∀ x y, toFun (L.add x y) = L.add (toFun x) (toFun y)

/-- Zero endomorphism in `End_ℤ(L)`. -/
def zeroAddEnd (L : DivRing) : AddEnd L where
  toFun := fun _ => L.zero
  map_add := fun _ _ => (L.add_zero L.zero).symm

/-- Identity endomorphism in `End_ℤ(L)`. -/
def idAddEnd (L : DivRing) : AddEnd L where
  toFun := fun x => x
  map_add := fun _ _ => rfl

/-- Pointwise sum of additive endomorphisms. -/
def addAddEnd (L : DivRing) (f g : AddEnd L) : AddEnd L where
  toFun := fun x => L.add (f.toFun x) (g.toFun x)
  map_add := fun x y => by
    rw [f.map_add, g.map_add, L.add_assoc, ← L.add_assoc (f.toFun y),
        L.add_comm (f.toFun y) (g.toFun x), L.add_assoc, ← L.add_assoc]

/-- Pointwise negation of an additive endomorphism. -/
def negAddEnd (L : DivRing) (f : AddEnd L) : AddEnd L where
  toFun := fun x => L.neg (f.toFun x)
  map_add := fun x y => by
    rw [f.map_add]
    have h : L.add (L.add (f.toFun x) (f.toFun y))
        (L.add (L.neg (f.toFun x)) (L.neg (f.toFun y))) = L.zero := by
      rw [L.add_assoc, ← L.add_assoc (f.toFun y), L.add_comm (f.toFun y) (L.neg (f.toFun x)),
          L.add_assoc, L.add_comm (f.toFun y) (L.neg (f.toFun y)), L.add_left_neg, L.add_zero,
          L.add_comm, L.add_left_neg]
    have h2 := congrArg (L.add (L.neg (L.add (f.toFun x) (f.toFun y)))) h
    rw [← L.add_assoc, L.add_left_neg, L.zero_add, L.add_zero] at h2
    exact h2.symm

/-- Composition `f ∘ g` in `End_ℤ(L)`. -/
def compAddEnd (L : DivRing) (f g : AddEnd L) : AddEnd L where
  toFun := fun x => f.toFun (g.toFun x)
  map_add := fun x y => by rw [g.map_add, f.map_add]

/-- Left multiplication operator `L_a : x ↦ a · x` in `End_ℤ(L)`. -/
def leftOp (L : DivRing) (a : L.Carrier) : AddEnd L where
  toFun := fun x => L.mul a x
  map_add := fun x y => L.left_distrib a x y

/-- Left `L`-scalar multiplication `a · f = L_a ∘ f` on `End_ℤ(L)`. -/
def leftScale (L : DivRing) (a : L.Carrier) (f : AddEnd L) : AddEnd L :=
  compAddEnd L (leftOp L a) f

/-- Iterated composition `f^k` in `End_ℤ(L)`. -/
def iterComp (L : DivRing) (f : AddEnd L) : Nat → AddEnd L
  | 0 => idAddEnd L
  | k + 1 => compAddEnd L f (iterComp L f k)

/--
A Jacobson–Bourbaki subring of `End_ℤ(L)`: a unital subring of `End_ℤ(L)` containing all left
multiplications `L_a` (`a ∈ L`) (equivalently, a left `L`-subspace and unital subring).
-/
structure JBSubring (L : DivRing) where
  mem : AddEnd L → Prop
  zero_mem : mem (zeroAddEnd L)
  one_mem : mem (idAddEnd L)
  add_mem : ∀ {f g}, mem f → mem g → mem (addAddEnd L f g)
  neg_mem : ∀ {f}, mem f → mem (negAddEnd L f)
  comp_mem : ∀ {f g}, mem f → mem g → mem (compAddEnd L f g)
  leftOp_mem : ∀ a : L.Carrier, mem (leftOp L a)

/--
The **finite topology** (Krull-type pointwise convergence topology) closedness predicate on
`End_ℤ(L)`: a subset `P` is closed iff any `f ∈ End_ℤ(L)` that can be matched on every finite
list `S ⊆ L` by an element of `P` already belongs to `P`.
-/
def IsFiniteClosed (L : DivRing) (P : AddEnd L → Prop) : Prop :=
  ∀ f : AddEnd L,
    (∀ S : List L.Carrier, ∃ g : AddEnd L, P g ∧ ∀ x ∈ S, g.toFun x = f.toFun x) →
    P f

/--
The Jacobson–Bourbaki map `Φ(K) = End_{K_R}(L)`: right `K`-linear additive endomorphisms of `L`.
-/
def jbPhi (L : DivRing) (K : SubDivRing L) : JBSubring L where
  mem := fun f => ∀ x k : L.Carrier, K.mem k → f.toFun (L.mul x k) = L.mul (f.toFun x) k
  zero_mem := fun _ k _ => by
    change L.zero = L.mul L.zero k
    have h : L.add (L.mul L.zero k) (L.mul L.zero k) = L.mul L.zero k := by
      rw [← L.right_distrib, L.zero_add]
    have h2 := congrArg (L.add (L.neg (L.mul L.zero k))) h
    rw [← L.add_assoc, L.add_left_neg, L.zero_add] at h2
    exact h2.symm
  one_mem := fun _ _ _ => rfl
  add_mem := fun hf hg x k hk => by
    change L.add _ _ = L.mul (L.add _ _) k
    rw [hf x k hk, hg x k hk, L.right_distrib]
  neg_mem := fun {f} hf x k hk => by
    change L.neg (f.toFun (L.mul x k)) = L.mul (L.neg (f.toFun x)) k
    rw [hf x k hk]
    have h : L.add (L.mul (L.neg (f.toFun x)) k) (L.mul (f.toFun x) k) = L.zero := by
      rw [← L.right_distrib, L.add_left_neg]
      have hz : L.add (L.mul L.zero k) (L.mul L.zero k) = L.mul L.zero k := by
        rw [← L.right_distrib, L.zero_add]
      have hz2 := congrArg (L.add (L.neg (L.mul L.zero k))) hz
      rw [← L.add_assoc, L.add_left_neg, L.zero_add] at hz2
      exact hz2
    have h2 := congrArg (fun z => L.add z (L.neg (L.mul (f.toFun x) k))) h
    rw [L.add_assoc, L.add_comm (L.mul (f.toFun x) k), L.add_left_neg, L.add_zero, L.zero_add] at h2
    exact h2.symm
  comp_mem := fun hf hg x k hk => by
    dsimp only [compAddEnd]
    rw [hg x k hk, hf _ k hk]
  leftOp_mem := fun a x k _ => (L.mul_assoc a x k).symm

/--
The Jacobson–Bourbaki map `Ψ(A)`: scalars `k ∈ L` whose right multiplication commutes with `A`.
-/
def jbPsi (L : DivRing) (A : JBSubring L) : SubDivRing L where
  mem := fun k => ∀ f : AddEnd L, A.mem f → ∀ x : L.Carrier, f.toFun (L.mul x k) = L.mul (f.toFun x) k
  zero_mem := fun f _ x => by
    have hzR : ∀ u : L.Carrier, L.mul u L.zero = L.zero := fun u => by
      have h : L.add (L.mul u L.zero) (L.mul u L.zero) = L.mul u L.zero := by
        rw [← L.left_distrib, L.zero_add]
      have h2 := congrArg (L.add (L.neg (L.mul u L.zero))) h
      rw [← L.add_assoc, L.add_left_neg, L.zero_add] at h2
      exact h2
    have hfz : f.toFun L.zero = L.zero := by
      have h : L.add (f.toFun L.zero) (f.toFun L.zero) = f.toFun L.zero := by
        rw [← f.map_add, L.zero_add]
      have h2 := congrArg (L.add (L.neg (f.toFun L.zero))) h
      rw [← L.add_assoc, L.add_left_neg, L.zero_add] at h2
      exact h2
    rw [hzR x, hzR (f.toFun x), hfz]
  one_mem := fun f _ x => by rw [L.mul_one, L.mul_one]
  add_mem := fun ha hb f hf x => by
    rw [L.left_distrib, f.map_add, ha f hf x, hb f hf x, L.left_distrib]
  neg_mem := fun {a} ha f hf x => by
    have h : L.add (f.toFun (L.mul x (L.neg a))) (f.toFun (L.mul x a)) = L.zero := by
      rw [← f.map_add, ← L.left_distrib, L.add_comm (L.neg a) a, L.add_comm a (L.neg a), L.add_left_neg]
      have hzR : L.mul x L.zero = L.zero := by
        have hz : L.add (L.mul x L.zero) (L.mul x L.zero) = L.mul x L.zero := by
          rw [← L.left_distrib, L.zero_add]
        have hz2 := congrArg (L.add (L.neg (L.mul x L.zero))) hz
        rw [← L.add_assoc, L.add_left_neg, L.zero_add] at hz2
        exact hz2
      rw [hzR]
      have hfz : L.add (f.toFun L.zero) (f.toFun L.zero) = f.toFun L.zero := by
        rw [← f.map_add, L.zero_add]
      have hfz2 := congrArg (L.add (L.neg (f.toFun L.zero))) hfz
      rw [← L.add_assoc, L.add_left_neg, L.zero_add] at hfz2
      exact hfz2
    have hR : L.add (L.mul (f.toFun x) (L.neg a)) (L.mul (f.toFun x) a) = L.zero := by
      rw [← L.left_distrib, L.add_left_neg]
      have hz : L.add (L.mul (f.toFun x) L.zero) (L.mul (f.toFun x) L.zero) = L.mul (f.toFun x) L.zero := by
        rw [← L.left_distrib, L.zero_add]
      have hz2 := congrArg (L.add (L.neg (L.mul (f.toFun x) L.zero))) hz
      rw [← L.add_assoc, L.add_left_neg, L.zero_add] at hz2
      exact hz2
    rw [ha f hf x] at h
    have h2 := congrArg (fun z => L.add z (L.neg (L.mul (f.toFun x) a))) h
    have h3 := congrArg (fun z => L.add z (L.neg (L.mul (f.toFun x) a))) hR
    rw [L.add_assoc, L.add_comm (L.mul (f.toFun x) a), L.add_left_neg, L.add_zero, L.zero_add] at h2 h3
    exact h2.trans h3.symm
  mul_mem := fun ha hb f hf x => by
    rw [← L.mul_assoc, hb f hf (L.mul x _), ha f hf x, L.mul_assoc]
  inv_mem := fun {a} ha hne f hf x => by
    have h1 := ha f hf (L.mul x (L.inv a))
    rw [L.mul_assoc, L.inv_mul_cancel a hne, L.mul_one] at h1
    have h2 := congrArg (fun z => L.mul z (L.inv a)) h1
    rw [L.mul_assoc, L.mul_inv_cancel a hne, L.mul_one] at h2
    exact h2.symm

/-- Finite right linear combination `∑_{i < n} e_i · c_i` in `L`. -/
def rightLinComb (L : DivRing) : ∀ {n : Nat}, (Fin n → L.Carrier) → (Fin n → L.Carrier) → L.Carrier
  | 0, _, _ => L.zero
  | _ + 1, e, c =>
      L.add (L.mul (e ⟨0, Nat.zero_lt_succ _⟩) (c ⟨0, Nat.zero_lt_succ _⟩))
        (rightLinComb L (fun i => e ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
          (fun i => c ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩))

/-- `L` has a finite right `K`-basis of size `n` (so `[L : K]_R = n`). -/
def HasRightBasis (L : DivRing) (K : SubDivRing L) (n : Nat) : Prop :=
  ∃ e : Fin n → L.Carrier,
    (∀ c : Fin n → L.Carrier, (∀ i, K.mem (c i)) → rightLinComb L e c = L.zero → ∀ i, c i = L.zero) ∧
    (∀ x : L.Carrier, ∃ c : Fin n → L.Carrier, (∀ i, K.mem (c i)) ∧ rightLinComb L e c = x)

/-- Finite left `L`-linear combination `∑_{i < n} c_i · g_i` in `End_ℤ(L)`. -/
def leftLinComb (L : DivRing) : ∀ {n : Nat}, (Fin n → L.Carrier) → (Fin n → AddEnd L) → AddEnd L
  | 0, _, _ => zeroAddEnd L
  | _ + 1, c, g =>
      addAddEnd L (leftScale L (c ⟨0, Nat.zero_lt_succ _⟩) (g ⟨0, Nat.zero_lt_succ _⟩))
        (leftLinComb L (fun i => c ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)
          (fun i => g ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩))

/-- Left `L`-linear independence of a tuple `g : Fin n → AddEnd L`. -/
def IsLeftLinIndep (L : DivRing) {n : Nat} (g : Fin n → AddEnd L) : Prop :=
  ∀ c : Fin n → L.Carrier, (∀ x : L.Carrier, (leftLinComb L c g).toFun x = L.zero) →
    ∀ i : Fin n, c i = L.zero

/-- A `JBSubring` `A` has a finite left `L`-basis of size `n` (so `dim_L(A) = n`). -/
def HasLeftBasis (L : DivRing) (A : JBSubring L) (n : Nat) : Prop :=
  ∃ g : Fin n → AddEnd L,
    (∀ i, A.mem (g i)) ∧
    IsLeftLinIndep L g ∧
    (∀ f : AddEnd L, A.mem f → ∃ c : Fin n → L.Carrier, ∀ x, (leftLinComb L c g).toFun x = f.toFun x)

/-- Ring automorphism of `L`. -/
structure RingAut (L : DivRing) where
  toEnd : AddEnd L
  invEnd : AddEnd L
  map_one : toEnd.toFun L.one = L.one
  map_mul : ∀ x y, toEnd.toFun (L.mul x y) = L.mul (toEnd.toFun x) (toEnd.toFun y)
  left_inv : ∀ x, invEnd.toFun (toEnd.toFun x) = x
  right_inv : ∀ x, toEnd.toFun (invEnd.toFun x) = x

/-- A finite group of automorphisms of `L` given as a duplicate-free list `G`. -/
structure FiniteAutGroup (L : DivRing) where
  elems : List (RingAut L)
  nodup : ∀ (i j : Fin elems.length),
    (∀ x, (elems.get i).toEnd.toFun x = (elems.get j).toEnd.toFun x) → i = j
  id_mem : ∃ i : Fin elems.length, ∀ x, (elems.get i).toEnd.toFun x = x
  mul_mem : ∀ (i j : Fin elems.length), ∃ k : Fin elems.length,
    ∀ x, (elems.get k).toEnd.toFun x = (elems.get i).toEnd.toFun ((elems.get j).toEnd.toFun x)
  inv_mem : ∀ (i : Fin elems.length), ∃ j : Fin elems.length,
    ∀ x, (elems.get j).toEnd.toFun x = (elems.get i).invEnd.toFun x

/-- Fixed subfield `L^G` of a finite automorphism group `G`. -/
def fixedSubfield (L : DivRing) (G : FiniteAutGroup L) : SubDivRing L where
  mem := fun x => ∀ i : Fin G.elems.length, (G.elems.get i).toEnd.toFun x = x
  zero_mem := fun i => by
    have h : L.add ((G.elems.get i).toEnd.toFun L.zero) ((G.elems.get i).toEnd.toFun L.zero) =
        (G.elems.get i).toEnd.toFun L.zero := by
      rw [← (G.elems.get i).toEnd.map_add, L.zero_add]
    have h2 := congrArg (L.add (L.neg ((G.elems.get i).toEnd.toFun L.zero))) h
    rw [← L.add_assoc, L.add_left_neg, L.zero_add] at h2
    exact h2
  one_mem := fun i => (G.elems.get i).map_one
  add_mem := fun ha hb i => by rw [(G.elems.get i).toEnd.map_add, ha i, hb i]
  neg_mem := fun {a} ha i => by
    have h : L.add ((G.elems.get i).toEnd.toFun (L.neg a)) ((G.elems.get i).toEnd.toFun a) = L.zero := by
      rw [← (G.elems.get i).toEnd.map_add, L.add_left_neg]
      have hz : L.add ((G.elems.get i).toEnd.toFun L.zero) ((G.elems.get i).toEnd.toFun L.zero) =
          (G.elems.get i).toEnd.toFun L.zero := by
        rw [← (G.elems.get i).toEnd.map_add, L.zero_add]
      have hz2 := congrArg (L.add (L.neg ((G.elems.get i).toEnd.toFun L.zero))) hz
      rw [← L.add_assoc, L.add_left_neg, L.zero_add] at hz2
      exact hz2
    rw [ha i] at h
    have h2 := congrArg (fun z => L.add z (L.neg a)) h
    rw [L.add_assoc, L.add_comm a (L.neg a), L.add_left_neg, L.add_zero, L.zero_add] at h2
    exact h2
  mul_mem := fun ha hb i => by rw [(G.elems.get i).map_mul, ha i, hb i]
  inv_mem := fun {a} ha hne i => by
    have h1 : L.mul ((G.elems.get i).toEnd.toFun a) ((G.elems.get i).toEnd.toFun (L.inv a)) = L.one := by
      rw [← (G.elems.get i).map_mul, L.mul_inv_cancel a hne, (G.elems.get i).map_one]
    rw [ha i] at h1
    have h2 := congrArg (L.mul (L.inv a)) h1
    rw [← L.mul_assoc, L.inv_mul_cancel a hne, L.one_mul, L.mul_one] at h2
    exact h2

/-- A derivation `D ∈ End_ℤ(L)` satisfies the Leibniz rule `D(xy) = D(x)y + xD(y)`. -/
def IsDerivation (L : DivRing) (D : AddEnd L) : Prop :=
  ∀ x y : L.Carrier, D.toFun (L.mul x y) = L.add (L.mul (D.toFun x) y) (L.mul x (D.toFun y))

/-- Field of constants `ker(D) = {k ∈ L | D(k) = 0}` of a derivation `D`. -/
def constSubfield (L : DivRing) (D : AddEnd L) (hD : IsDerivation L D) : SubDivRing L where
  mem := fun k => D.toFun k = L.zero
  zero_mem := by
    have h : L.add (D.toFun L.zero) (D.toFun L.zero) = D.toFun L.zero := by
      rw [← D.map_add, L.zero_add]
    have h2 := congrArg (L.add (L.neg (D.toFun L.zero))) h
    rw [← L.add_assoc, L.add_left_neg, L.zero_add] at h2
    exact h2
  one_mem := by
    have h := hD L.one L.one
    rw [L.mul_one, L.mul_one, L.one_mul] at h
    have h2 := congrArg (L.add (L.neg (D.toFun L.one))) h
    rw [L.add_left_neg, ← L.add_assoc, L.add_left_neg, L.zero_add] at h2
    exact h2.symm
  add_mem := fun ha hb => by rw [D.map_add, ha, hb, L.zero_add]
  neg_mem := fun {a} ha => by
    have hz : D.toFun L.zero = L.zero := by
      have h : L.add (D.toFun L.zero) (D.toFun L.zero) = D.toFun L.zero := by
        rw [← D.map_add, L.zero_add]
      have h2 := congrArg (L.add (L.neg (D.toFun L.zero))) h
      rw [← L.add_assoc, L.add_left_neg, L.zero_add] at h2
      exact h2
    have h : L.add (D.toFun (L.neg a)) (D.toFun a) = L.zero := by
      rw [← D.map_add, L.add_left_neg, hz]
    rw [ha, L.add_zero] at h
    exact h
  mul_mem := fun {a b} ha hb => by
    rw [hD a b, ha, hb]
    have hzL : ∀ u, L.mul L.zero u = L.zero := fun u => by
      have h : L.add (L.mul L.zero u) (L.mul L.zero u) = L.mul L.zero u := by
        rw [← L.right_distrib, L.zero_add]
      have h2 := congrArg (L.add (L.neg (L.mul L.zero u))) h
      rw [← L.add_assoc, L.add_left_neg, L.zero_add] at h2
      exact h2
    have hzR : ∀ u, L.mul u L.zero = L.zero := fun u => by
      have h : L.add (L.mul u L.zero) (L.mul u L.zero) = L.mul u L.zero := by
        rw [← L.left_distrib, L.zero_add]
      have h2 := congrArg (L.add (L.neg (L.mul u L.zero))) h
      rw [← L.add_assoc, L.add_left_neg, L.zero_add] at h2
      exact h2
    rw [hzL b, hzR a, L.zero_add]
  inv_mem := fun {a} ha hne => by
    have h1 := hD a (L.inv a)
    rw [L.mul_inv_cancel a hne, ha] at h1
    have hD1 : D.toFun L.one = L.zero := by
      have h := hD L.one L.one
      rw [L.mul_one, L.mul_one, L.one_mul] at h
      have h2 := congrArg (L.add (L.neg (D.toFun L.one))) h
      rw [L.add_left_neg, ← L.add_assoc, L.add_left_neg, L.zero_add] at h2
      exact h2.symm
    have hzL : L.mul L.zero (L.inv a) = L.zero := by
      have h : L.add (L.mul L.zero (L.inv a)) (L.mul L.zero (L.inv a)) = L.mul L.zero (L.inv a) := by
        rw [← L.right_distrib, L.zero_add]
      have h2 := congrArg (L.add (L.neg (L.mul L.zero (L.inv a)))) h
      rw [← L.add_assoc, L.add_left_neg, L.zero_add] at h2
      exact h2
    rw [hD1, hzL, L.zero_add] at h1
    have h2 := congrArg (L.mul (L.inv a)) h1
    rw [← L.mul_assoc, L.inv_mul_cancel a hne, L.one_mul] at h2
    have hzR : L.mul (L.inv a) L.zero = L.zero := by
      have h : L.add (L.mul (L.inv a) L.zero) (L.mul (L.inv a) L.zero) = L.mul (L.inv a) L.zero := by
        rw [← L.left_distrib, L.zero_add]
      have h3 := congrArg (L.add (L.neg (L.mul (L.inv a) L.zero))) h
      rw [← L.add_assoc, L.add_left_neg, L.zero_add] at h3
      exact h3
    rw [hzR] at h2
    exact h2.symm

/--
Main theorem for MO 62756 (*Jacobson–Bourbaki correspondence*):
1. **Infinite-Dimensional Topological Jacobson–Bourbaki Correspondence (Krull-type finite topology)**:
   For any division ring `L`, `Φ` and `Ψ` form an order-reversing bijection between arbitrary
   sub-division rings `K ⊆ L` and finite-topology-closed `JBSubring`s `A ⊆ End_ℤ(L)`.
2. **Finite-Dimensional Jacobson–Bourbaki Correspondence**:
   Every finite-dimensional `A : JBSubring L` is automatically closed in the finite topology,
   and `[L : K]_R = n ↔ dim_L(Φ(K)) = n` (with `Φ(Ψ(A)) = A` and `[L : Ψ(A)]_R = n`).
3. **Applications**:
   - (3a) Classical finite Galois correspondence (Artin's theorem `[L : L^G] = |G|` and
     `End_{L^G}(L) = span_L(G)` via Dedekind independence + Jacobson–Bourbaki).
   - (3b) Purely inseparable exponent-1 derivation correspondence (Jacobson 1944): for a
     derivation `D` on a characteristic-`p` field `L` with `D^p = c · D`, every `x ∈ L` satisfies
     `x^p ∈ ker(D)`, `span_L{id, D, ..., D^{p-1}}` is a `JBSubring` with `Ψ(A_D) = ker(D)`, and
     left `L`-independence of `{id, ..., D^{p-1}}` yields `[L : ker(D)] = p` and
     `End_{ker(D)}(L) = A_D`.
4. **Non-Degenerate Positive & Negative Witnesses**:
   - (4a) Necessity of finite-topology closure in infinite dimension (`∃ L A, ¬ IsFiniteClosed L A.mem`
     and `∃ f ∈ Φ(Ψ(A)) \ A`);
   - (4b) Non-trivial finite Galois witness (`|G| = 2`, `[L : L^G] = 2`);
   - (4c) Non-trivial purely inseparable derivation witness (`char = 2`, `D² = 0`, `[L : ker(D)] = 2`,
     yet every `ker(D)`-automorphism of `L` is the identity).
-/
theorem main :
    -- Part 1: Infinite-dimensional topological Jacobson-Bourbaki correspondence
    (∀ (L : DivRing),
      (∀ K : SubDivRing L,
        IsFiniteClosed L (jbPhi L K).mem ∧
        ∀ x : L.Carrier, (jbPsi L (jbPhi L K)).mem x ↔ K.mem x) ∧
      (∀ A : JBSubring L,
        IsFiniteClosed L A.mem →
        ∀ f : AddEnd L, (jbPhi L (jbPsi L A)).mem f ↔ A.mem f) ∧
      (∀ K1 K2 : SubDivRing L,
        (∀ x, K1.mem x → K2.mem x) → ∀ f, (jbPhi L K2).mem f → (jbPhi L K1).mem f) ∧
      (∀ A1 A2 : JBSubring L,
        (∀ f, A1.mem f → A2.mem f) → ∀ x, (jbPsi L A2).mem x → (jbPsi L A1).mem x)) ∧
    -- Part 2: Finite-dimensional Jacobson-Bourbaki correspondence
    (∀ (L : DivRing),
      (∀ (A : JBSubring L) (n : Nat), HasLeftBasis L A n → IsFiniteClosed L A.mem) ∧
      (∀ (K : SubDivRing L) (n : Nat), HasRightBasis L K n ↔ HasLeftBasis L (jbPhi L K) n) ∧
      (∀ (A : JBSubring L) (n : Nat), HasLeftBasis L A n →
        HasRightBasis L (jbPsi L A) n ∧
        ∀ f : AddEnd L, (jbPhi L (jbPsi L A)).mem f ↔ A.mem f)) ∧
    -- Part 3a: Application to classical finite Galois correspondence (Artin-Dedekind)
    (∀ (L : DivRing) (_ : IsComm L) (G : FiniteAutGroup L),
      ∃ A : JBSubring L,
        (∀ f : AddEnd L, A.mem f ↔
          ∃ c : Fin G.elems.length → L.Carrier,
            ∀ x, (leftLinComb L c (fun i => (G.elems.get i).toEnd)).toFun x = f.toFun x) ∧
        HasLeftBasis L A G.elems.length ∧
        (∀ x, (jbPsi L A).mem x ↔ (fixedSubfield L G).mem x) ∧
        HasRightBasis L (fixedSubfield L G) G.elems.length ∧
        (∀ f, (jbPhi L (fixedSubfield L G)).mem f ↔ A.mem f)) ∧
    -- Part 3b: Application to purely inseparable exponent-1 derivation correspondence
    (∀ (L : DivRing) (_ : IsComm L) (p : Nat) (_ : 2 ≤ p)
        (_ : natMul L p L.one = L.zero)
        (D : AddEnd L) (hD : IsDerivation L D) (c : L.Carrier)
        (_ : ∀ x, (iterComp L D p).toFun x = L.mul c (D.toFun x)),
      (∀ x : L.Carrier, (constSubfield L D hD).mem (ringPow L x p)) ∧
      ∃ A : JBSubring L,
        (∀ f : AddEnd L, A.mem f ↔
          ∃ coeff : Fin p → L.Carrier,
            ∀ x, (leftLinComb L coeff (fun i => iterComp L D i.1)).toFun x = f.toFun x) ∧
        (∀ x, (jbPsi L A).mem x ↔ (constSubfield L D hD).mem x) ∧
        (IsLeftLinIndep L (fun i : Fin p => iterComp L D i.1) →
          HasLeftBasis L A p ∧
          HasRightBasis L (constSubfield L D hD) p ∧
          ∀ f, (jbPhi L (constSubfield L D hD)).mem f ↔ A.mem f)) ∧
    -- Part 4a: Non-degenerate infinite-dimensional witness that finite-topology closure is necessary
    (∃ (L : DivRing) (A : JBSubring L),
      ¬ IsFiniteClosed L A.mem ∧
      ∃ f : AddEnd L, (jbPhi L (jbPsi L A)).mem f ∧ ¬ A.mem f) ∧
    -- Part 4b: Non-degenerate finite Galois witness (|G| = 2, [L : L^G] = 2)
    (∃ (L : DivRing) (_ : IsComm L) (G : FiniteAutGroup L),
      G.elems.length = 2 ∧ HasRightBasis L (fixedSubfield L G) 2) ∧
    -- Part 4c: Non-degenerate purely inseparable derivation witness with trivial Galois group
    (∃ (L : DivRing) (_ : IsComm L) (D : AddEnd L) (hD : IsDerivation L D),
      natMul L 2 L.one = L.zero ∧
      (∀ x, (iterComp L D 2).toFun x = L.zero) ∧
      HasRightBasis L (constSubfield L D hD) 2 ∧
      ∀ σ : RingAut L,
        (∀ k, (constSubfield L D hD).mem k → σ.toEnd.toFun k = k) →
        ∀ x, σ.toEnd.toFun x = x) := by
  sorry

end OMA.S_mo_62756
