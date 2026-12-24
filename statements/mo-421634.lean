import Mathlib.Init

/-!
# Formalization of MathOverflow 421634
## Alternative formulation of the Ferrero-Washington Theorem

Let $p$ be a prime, $\psi : G_{\mathbb{Q}} \to \mathbb{Z}_p^\times$ a finite-order
Dirichlet character which is unramified at $p$ and odd, and
$C = \mu_{p^\infty} \otimes \psi^{-1} \cong \mathbb{Q}_p / \mathbb{Z}_p$.
Greenberg and Vatsal (*On the Iwasawa invariants of elliptic curves*, §2) observe
that the classical Ferrero-Washington theorem ($\mu(X(F_\infty)) = 0$ for the
cyclotomic $\mathbb{Z}_p$-extension $F_\infty / F$ of a finite abelian extension
$F / \mathbb{Q}$) implies that the Pontryagin dual $S_C(\mathbb{Q}_\infty)^\wedge$
of the Greenberg Selmer group $S_C(\mathbb{Q}_\infty) \subseteq H^1(\mathbb{Q}_\infty, C)$
has Iwasawa $\mu$-invariant zero.

We formalize:
1. The concrete Prüfer $p$-group $\mathbb{Q}_p / \mathbb{Z}_p$, Iwasawa
   $\Lambda$-modules, Pontryagin duality $D^\wedge = \mathrm{Hom}(D, \mathbb{Q}_p / \mathbb{Z}_p)$,
   and the $\mu = 0$ criterion ($M / pM$ finite).
2. Concrete group cohomology $H^1(\Delta, C)$ (1-cocycles modulo 1-coboundaries)
   for a finite Galois group $\Delta = \mathrm{Gal}(F_\infty / \mathbb{Q}_\infty)$
   acting on $C = \mathbb{Q}_p / \mathbb{Z}_p$, and finiteness of $H^1(\Delta, C)[p]$.
3. The exact Pontryagin duality criterion: $D[p]$ finite implies $D^\wedge / p D^\wedge$
   finite (via divisibility / injectivity of $\mathbb{Q}_p / \mathbb{Z}_p$).
4. The Greenberg-Vatsal implication: combining classical Ferrero-Washington
   ($\mu(X(F_\infty)) = 0$), the Kummer exact sequence over $F_\infty$, and
   inflation-restriction from $\mathbb{Q}_\infty$ to $F_\infty$ yields
   $\mu(S_C(\mathbb{Q}_\infty)^\wedge) = 0$.
5. Non-triviality of `HasMuZero`: the $\Lambda$-module $\Lambda / (p) \cong \mathbb{F}_p[[T]]$
   fails `HasMuZero`.
-/

namespace OMA.S_mo_421634

/-- Primality of a natural number. -/
def IsPrimeNat (p : Nat) : Prop :=
  p ≥ 2 ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Finiteness of a type via a surjection from `Fin n`. -/
def IsFiniteType (α : Type) : Prop :=
  ∃ n : Nat, ∃ f : Fin n → α, ∀ x : α, ∃ i : Fin n, f i = x

/-- Concrete abelian group. -/
structure AbGrp where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero

/-- Natural-number scalar multiplication in an abelian group. -/
def nsmul (G : AbGrp) : Nat → G.carrier → G.carrier
  | 0, _ => G.zero
  | n + 1, x => G.add (nsmul G n x) x

/-- Homomorphism of abelian groups. -/
structure AbHom (G H : AbGrp) where
  toFun : G.carrier → H.carrier
  map_add : ∀ x y, toFun (G.add x y) = H.add (toFun x) (toFun y)

/-- The $p$-torsion subgroup $G[p] = \{x \in G \mid p \cdot x = 0\}$. -/
def PTorsion (p : Nat) (G : AbGrp) : Type :=
  { x : G.carrier // nsmul G p x = G.zero }

/-- The congruence relation $x \equiv y \pmod{pG}$. -/
def ModPRel (p : Nat) (G : AbGrp) (x y : G.carrier) : Prop :=
  ∃ z : G.carrier, G.add x (G.neg y) = nsmul G p z

/-- The quotient $G / pG$. -/
def ModPQuot (p : Nat) (G : AbGrp) : Type :=
  Quot (ModPRel p G)

/-- An Iwasawa $\Lambda$-module, modeled as an abelian group equipped with the
commuting action of a topological generator $\gamma \in \Gamma \cong \mathbb{Z}_p$. -/
structure LambdaMod extends AbGrp where
  gamma : carrier → carrier
  gamma_add : ∀ x y, gamma (add x y) = add (gamma x) (gamma y)

/-- Vanishing of the Iwasawa $\mu$-invariant for a finitely generated torsion
$\Lambda$-module $M$: equivalently, $M / pM$ is finite. -/
def HasMuZero (p : Nat) (M : LambdaMod) : Prop :=
  IsFiniteType (ModPQuot p M.toAbGrp)

/-- Equivalence relation on $\mathbb{Z} \times \mathbb{N}$ defining $\mathbb{Q}_p / \mathbb{Z}_p$:
$(a, k) \sim (b, m) \iff a p^m - b p^k \in p^{k+m} \mathbb{Z}$. -/
def PruferRel (p : Nat) (x y : Int × Nat) : Prop :=
  ∃ q : Int, x.1 * Int.ofNat (p ^ y.2) - y.1 * Int.ofNat (p ^ x.2) =
    q * Int.ofNat (p ^ (x.2 + y.2))

/-- Carrier of the Prüfer $p$-group $\mathbb{Q}_p / \mathbb{Z}_p$. -/
def PruferCarrier (p : Nat) : Type :=
  Quot (PruferRel p)

/-- Raw addition on $\mathbb{Z} \times \mathbb{N}$ representing $a/p^k + b/p^m$. -/
def pruferAddRaw (p : Nat) (x y : Int × Nat) : Int × Nat :=
  (x.1 * Int.ofNat (p ^ y.2) + y.1 * Int.ofNat (p ^ x.2), x.2 + y.2)

/-- Addition on the Prüfer $p$-group $\mathbb{Q}_p / \mathbb{Z}_p$. -/
def pruferAdd (p : Nat) : PruferCarrier p → PruferCarrier p → PruferCarrier p :=
  have pow_mul : ∀ a b : Nat, Int.ofNat (p ^ (a + b)) = Int.ofNat (p ^ a) * Int.ofNat (p ^ b) :=
    fun a b => by rw [Nat.pow_add]; rfl
  Quot.lift
    (fun x => Quot.lift (fun y => Quot.mk (PruferRel p) (pruferAddRaw p x y))
      (fun y1 y2 h => by
        apply Quot.sound
        rcases h with ⟨q, hq⟩
        refine ⟨q, ?_⟩
        dsimp only [pruferAddRaw]
        have heq : (x.2 + y1.2) + (x.2 + y2.2) = (y1.2 + y2.2) + (x.2 + x.2) := by omega
        rw [heq, pow_mul x.2 y2.2, pow_mul x.2 y1.2, pow_mul (y1.2 + y2.2) (x.2 + x.2),
          pow_mul x.2 x.2]
        have hq' : (y1.1 * Int.ofNat (p ^ y2.2) - y2.1 * Int.ofNat (p ^ y1.2)) *
            (Int.ofNat (p ^ x.2) * Int.ofNat (p ^ x.2)) =
            q * (Int.ofNat (p ^ (y1.2 + y2.2)) * (Int.ofNat (p ^ x.2) * Int.ofNat (p ^ x.2))) := by
          rw [hq, Int.mul_assoc]
        rw [← hq']
        have h1 : (x.1 * Int.ofNat (p ^ y1.2)) * (Int.ofNat (p ^ x.2) * Int.ofNat (p ^ y2.2)) =
            (x.1 * Int.ofNat (p ^ y2.2)) * (Int.ofNat (p ^ x.2) * Int.ofNat (p ^ y1.2)) := by
          rw [Int.mul_assoc, Int.mul_assoc,
            ← Int.mul_assoc (Int.ofNat (p ^ y1.2)) (Int.ofNat (p ^ x.2)),
            Int.mul_comm (Int.ofNat (p ^ y1.2)) (Int.ofNat (p ^ x.2)),
            Int.mul_assoc (Int.ofNat (p ^ x.2)),
            Int.mul_comm (Int.ofNat (p ^ y1.2)) (Int.ofNat (p ^ y2.2)),
            ← Int.mul_assoc (Int.ofNat (p ^ x.2)),
            Int.mul_comm (Int.ofNat (p ^ x.2)) (Int.ofNat (p ^ y2.2)),
            Int.mul_assoc (Int.ofNat (p ^ y2.2))]
        have h2 : (y1.1 * Int.ofNat (p ^ x.2)) * (Int.ofNat (p ^ x.2) * Int.ofNat (p ^ y2.2)) =
            (y1.1 * Int.ofNat (p ^ y2.2)) * (Int.ofNat (p ^ x.2) * Int.ofNat (p ^ x.2)) := by
          rw [Int.mul_assoc, Int.mul_assoc,
            ← Int.mul_assoc (Int.ofNat (p ^ x.2)) (Int.ofNat (p ^ x.2)),
            Int.mul_comm (Int.ofNat (p ^ x.2) * Int.ofNat (p ^ x.2)) (Int.ofNat (p ^ y2.2))]
        have h3 : (y2.1 * Int.ofNat (p ^ x.2)) * (Int.ofNat (p ^ x.2) * Int.ofNat (p ^ y1.2)) =
            (y2.1 * Int.ofNat (p ^ y1.2)) * (Int.ofNat (p ^ x.2) * Int.ofNat (p ^ x.2)) := by
          rw [Int.mul_assoc, Int.mul_assoc,
            ← Int.mul_assoc (Int.ofNat (p ^ x.2)) (Int.ofNat (p ^ x.2)),
            Int.mul_comm (Int.ofNat (p ^ x.2) * Int.ofNat (p ^ x.2)) (Int.ofNat (p ^ y1.2))]
        rw [Int.add_mul, Int.add_mul, Int.sub_mul, h1, h2, h3]
        omega))
    (fun x1 x2 h => funext fun y => by
      induction y using Quot.ind with | _ y0 =>
      apply Quot.sound
      rcases h with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      dsimp only [pruferAddRaw]
      have heq : (x1.2 + y0.2) + (x2.2 + y0.2) = (x1.2 + x2.2) + (y0.2 + y0.2) := by omega
      rw [heq, pow_mul x2.2 y0.2, pow_mul x1.2 y0.2, pow_mul (x1.2 + x2.2) (y0.2 + y0.2),
        pow_mul y0.2 y0.2]
      have hq' : (x1.1 * Int.ofNat (p ^ x2.2) - x2.1 * Int.ofNat (p ^ x1.2)) *
          (Int.ofNat (p ^ y0.2) * Int.ofNat (p ^ y0.2)) =
          q * (Int.ofNat (p ^ (x1.2 + x2.2)) * (Int.ofNat (p ^ y0.2) * Int.ofNat (p ^ y0.2))) := by
        rw [hq, Int.mul_assoc]
      rw [← hq']
      have h1 : (x1.1 * Int.ofNat (p ^ y0.2)) * (Int.ofNat (p ^ x2.2) * Int.ofNat (p ^ y0.2)) =
          (x1.1 * Int.ofNat (p ^ x2.2)) * (Int.ofNat (p ^ y0.2) * Int.ofNat (p ^ y0.2)) := by
        rw [Int.mul_assoc, Int.mul_assoc,
          ← Int.mul_assoc (Int.ofNat (p ^ y0.2)) (Int.ofNat (p ^ x2.2)),
          Int.mul_comm (Int.ofNat (p ^ y0.2)) (Int.ofNat (p ^ x2.2)), Int.mul_assoc]
      have h2 : (y0.1 * Int.ofNat (p ^ x1.2)) * (Int.ofNat (p ^ x2.2) * Int.ofNat (p ^ y0.2)) =
          (y0.1 * Int.ofNat (p ^ x2.2)) * (Int.ofNat (p ^ x1.2) * Int.ofNat (p ^ y0.2)) := by
        rw [Int.mul_assoc, Int.mul_assoc,
          ← Int.mul_assoc (Int.ofNat (p ^ x1.2)) (Int.ofNat (p ^ x2.2)),
          Int.mul_comm (Int.ofNat (p ^ x1.2)) (Int.ofNat (p ^ x2.2)), Int.mul_assoc]
      have h3 : (x2.1 * Int.ofNat (p ^ y0.2)) * (Int.ofNat (p ^ x1.2) * Int.ofNat (p ^ y0.2)) =
          (x2.1 * Int.ofNat (p ^ x1.2)) * (Int.ofNat (p ^ y0.2) * Int.ofNat (p ^ y0.2)) := by
        rw [Int.mul_assoc, Int.mul_assoc,
          ← Int.mul_assoc (Int.ofNat (p ^ y0.2)) (Int.ofNat (p ^ x1.2)),
          Int.mul_comm (Int.ofNat (p ^ y0.2)) (Int.ofNat (p ^ x1.2)), Int.mul_assoc]
      rw [Int.add_mul, Int.add_mul, Int.sub_mul, h1, h2, h3]
      omega)

/-- Negation on the Prüfer $p$-group $\mathbb{Q}_p / \mathbb{Z}_p$. -/
def pruferNeg (p : Nat) : PruferCarrier p → PruferCarrier p :=
  Quot.lift (fun x => Quot.mk (PruferRel p) (-x.1, x.2)) (fun x y h => by
    apply Quot.sound
    rcases h with ⟨q, hq⟩
    refine ⟨-q, ?_⟩
    change (-x.1) * Int.ofNat (p ^ y.2) - (-y.1) * Int.ofNat (p ^ x.2) =
      (-q) * Int.ofNat (p ^ (x.2 + y.2))
    rw [Int.neg_mul, Int.neg_mul, Int.neg_mul, ← hq]
    omega)

/-- The concrete Prüfer $p$-group $\mathbb{Q}_p / \mathbb{Z}_p$. -/
def pruferGrp (p : Nat) : AbGrp where
  carrier := PruferCarrier p
  zero := Quot.mk (PruferRel p) (0, 0)
  add := pruferAdd p
  neg := pruferNeg p
  add_assoc a b c := by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    induction c using Quot.ind with | _ z =>
    change Quot.mk (PruferRel p) (pruferAddRaw p (pruferAddRaw p x y) z) =
      Quot.mk (PruferRel p) (pruferAddRaw p x (pruferAddRaw p y z))
    apply Quot.sound
    refine ⟨0, ?_⟩
    dsimp only [pruferAddRaw]
    have hxy : Int.ofNat (p ^ (x.2 + y.2)) = Int.ofNat (p ^ x.2) * Int.ofNat (p ^ y.2) := by
      rw [Nat.pow_add]; rfl
    have hyz : Int.ofNat (p ^ (y.2 + z.2)) = Int.ofNat (p ^ y.2) * Int.ofNat (p ^ z.2) := by
      rw [Nat.pow_add]; rfl
    have heq : (x.2 + y.2) + z.2 = x.2 + (y.2 + z.2) := Nat.add_assoc x.2 y.2 z.2
    rw [heq, hxy, hyz, Int.zero_mul]
    have hlhs : ((x.1 * Int.ofNat (p ^ y.2) + y.1 * Int.ofNat (p ^ x.2)) * Int.ofNat (p ^ z.2) +
        z.1 * (Int.ofNat (p ^ x.2) * Int.ofNat (p ^ y.2))) =
        (x.1 * (Int.ofNat (p ^ y.2) * Int.ofNat (p ^ z.2)) +
        (y.1 * Int.ofNat (p ^ z.2) + z.1 * Int.ofNat (p ^ y.2)) * Int.ofNat (p ^ x.2)) := by
      rw [Int.add_mul, Int.add_mul, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc,
        Int.mul_comm (Int.ofNat (p ^ x.2)) (Int.ofNat (p ^ z.2)),
        Int.mul_comm (Int.ofNat (p ^ x.2)) (Int.ofNat (p ^ y.2)),
        Int.add_assoc, Int.mul_assoc]
    rw [hlhs, Int.sub_self]
  add_comm a b := by
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    change Quot.mk (PruferRel p) (pruferAddRaw p x y) =
      Quot.mk (PruferRel p) (pruferAddRaw p y x)
    apply Quot.sound
    refine ⟨0, ?_⟩
    dsimp only [pruferAddRaw]
    rw [Nat.add_comm y.2 x.2, Int.add_comm (x.1 * Int.ofNat (p ^ y.2)), Int.sub_self, Int.zero_mul]
  zero_add a := by
    induction a using Quot.ind with | _ x =>
    change Quot.mk (PruferRel p) (pruferAddRaw p (0, 0) x) = Quot.mk (PruferRel p) x
    apply Quot.sound
    refine ⟨0, ?_⟩
    dsimp only [pruferAddRaw]
    have h0 : Int.ofNat (p ^ 0) = 1 := rfl
    rw [h0, Nat.zero_add, Int.zero_mul, Int.zero_add, Int.mul_one, Int.sub_self, Int.zero_mul]
  add_left_neg a := by
    induction a using Quot.ind with | _ x =>
    change Quot.mk (PruferRel p) (pruferAddRaw p (-x.1, x.2) x) = Quot.mk (PruferRel p) (0, 0)
    apply Quot.sound
    refine ⟨0, ?_⟩
    dsimp only [pruferAddRaw]
    rw [Int.neg_mul, Int.add_left_neg, Int.zero_mul, Int.zero_mul, Int.sub_self, Int.zero_mul]

/-- The Pontryagin dual $D^\wedge = \mathrm{Hom}(D, \mathbb{Q}_p / \mathbb{Z}_p)$
of an Iwasawa $\Lambda$-module $D$, carrying the natural dual $\Lambda$-action. -/
def pontryaginDual (p : Nat) (D : LambdaMod) : LambdaMod where
  carrier := AbHom D.toAbGrp (pruferGrp p)
  zero :=
    { toFun := fun _ => (pruferGrp p).zero
      map_add := fun _ _ => ((pruferGrp p).zero_add _).symm }
  add φ ψ :=
    { toFun := fun x => (pruferGrp p).add (φ.toFun x) (ψ.toFun x)
      map_add := fun x y => by
        rw [φ.map_add, ψ.map_add, (pruferGrp p).add_assoc, (pruferGrp p).add_assoc]
        apply congrArg ((pruferGrp p).add (φ.toFun x))
        rw [← (pruferGrp p).add_assoc, (pruferGrp p).add_comm (φ.toFun y) (ψ.toFun x),
          (pruferGrp p).add_assoc] }
  neg φ :=
    { toFun := fun x => (pruferGrp p).neg (φ.toFun x)
      map_add := fun x y => by
        rw [φ.map_add]
        let a := φ.toFun x
        let b := φ.toFun y
        have h : (pruferGrp p).add ((pruferGrp p).add ((pruferGrp p).neg a) ((pruferGrp p).neg b))
            ((pruferGrp p).add a b) = (pruferGrp p).zero := by
          rw [(pruferGrp p).add_assoc, ← (pruferGrp p).add_assoc ((pruferGrp p).neg b) a b,
            (pruferGrp p).add_comm ((pruferGrp p).neg b) a, (pruferGrp p).add_assoc a,
            (pruferGrp p).add_left_neg, (pruferGrp p).add_comm a (pruferGrp p).zero,
            (pruferGrp p).zero_add, (pruferGrp p).add_left_neg]
        have h2 := congrArg (fun t => (pruferGrp p).add ((pruferGrp p).neg ((pruferGrp p).add a b)) t) h
        rw [← (pruferGrp p).add_assoc, (pruferGrp p).add_comm ((pruferGrp p).neg ((pruferGrp p).add a b)),
          (pruferGrp p).add_assoc, (pruferGrp p).add_left_neg,
          (pruferGrp p).add_comm _ (pruferGrp p).zero, (pruferGrp p).zero_add,
          (pruferGrp p).add_comm _ (pruferGrp p).zero, (pruferGrp p).zero_add] at h2
        exact h2.symm }
  add_assoc φ ψ χ := by
    cases φ; cases ψ; cases χ
    congr 1; funext x; exact (pruferGrp p).add_assoc _ _ _
  add_comm φ ψ := by
    cases φ; cases ψ
    congr 1; funext x; exact (pruferGrp p).add_comm _ _
  zero_add φ := by
    cases φ
    congr 1; funext x; exact (pruferGrp p).zero_add _
  add_left_neg φ := by
    cases φ
    congr 1; funext x; exact (pruferGrp p).add_left_neg _
  gamma φ :=
    { toFun := fun x => φ.toFun (D.gamma x)
      map_add := fun x y => by rw [D.gamma_add, φ.map_add] }
  gamma_add φ ψ := by
    cases φ; cases ψ; rfl

/-- A finite group $\Delta$. -/
structure FiniteGrp where
  carrier : Type
  one : carrier
  mul : carrier → carrier → carrier
  inv : carrier → carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_left_inv : ∀ a, mul (inv a) a = one
  finite : IsFiniteType carrier

/-- A left action of a finite group $\Delta$ on an abelian group $A$ by automorphisms. -/
structure GrpAction (G : FiniteGrp) (A : AbGrp) where
  act : G.carrier → A.carrier → A.carrier
  act_one : ∀ a, act G.one a = a
  act_mul : ∀ g h a, act (G.mul g h) a = act g (act h a)
  act_add : ∀ g a b, act g (A.add a b) = A.add (act g a) (act g b)

/-- A 1-cocycle in $Z^1(\Delta, A)$. -/
structure Cocycle1 (G : FiniteGrp) (A : AbGrp) (α : GrpAction G A) where
  toFun : G.carrier → A.carrier
  cocycle : ∀ g h, toFun (G.mul g h) = A.add (toFun g) (α.act g (toFun h))

/-- The 1-coboundary equivalence relation on $Z^1(\Delta, A)$. -/
def CoboundaryRel (G : FiniteGrp) (A : AbGrp) (α : GrpAction G A)
    (c1 c2 : Cocycle1 G A α) : Prop :=
  ∃ a : A.carrier, ∀ g, A.add (c1.toFun g) (A.neg (c2.toFun g)) = A.add (α.act g a) (A.neg a)

/-- Pointwise addition of 1-cocycles. -/
def cocycle1Add (G : FiniteGrp) (A : AbGrp) (α : GrpAction G A)
    (c1 c2 : Cocycle1 G A α) : Cocycle1 G A α where
  toFun g := A.add (c1.toFun g) (c2.toFun g)
  cocycle g h := by
    rw [c1.cocycle g h, c2.cocycle g h, α.act_add, A.add_assoc, A.add_assoc]
    apply congrArg (A.add (c1.toFun g))
    rw [← A.add_assoc, A.add_comm (α.act g (c1.toFun h)) (c2.toFun g), A.add_assoc]

/-- Pointwise negation of 1-cocycles. -/
def cocycle1Neg (G : FiniteGrp) (A : AbGrp) (α : GrpAction G A)
    (c : Cocycle1 G A α) : Cocycle1 G A α where
  toFun g := A.neg (c.toFun g)
  cocycle g h := by
    have neg_add : ∀ x y : A.carrier, A.neg (A.add x y) = A.add (A.neg x) (A.neg y) := fun x y => by
      have h1 : A.add (A.add (A.neg x) (A.neg y)) (A.add x y) = A.zero := by
        rw [A.add_assoc, ← A.add_assoc (A.neg y) x y, A.add_comm (A.neg y) x, A.add_assoc x,
          A.add_left_neg, A.add_comm x A.zero, A.zero_add, A.add_left_neg]
      have h2 := congrArg (fun t => A.add (A.neg (A.add x y)) t) h1
      rw [← A.add_assoc, A.add_comm (A.neg (A.add x y)), A.add_assoc, A.add_left_neg,
        A.add_comm _ A.zero, A.zero_add, A.add_comm _ A.zero, A.zero_add] at h2
      exact h2.symm
    have act_neg : ∀ (g : G.carrier) (a : A.carrier), α.act g (A.neg a) = A.neg (α.act g a) :=
      fun g a => by
        have h0 : α.act g A.zero = A.zero := by
          have hz := α.act_add g A.zero A.zero
          rw [A.zero_add] at hz
          have h2 := congrArg (fun t => A.add (A.neg (α.act g A.zero)) t) hz
          rw [A.add_left_neg, ← A.add_assoc, A.add_left_neg, A.zero_add] at h2
          exact h2.symm
        have h1 : A.add (α.act g (A.neg a)) (α.act g a) = A.zero := by
          rw [← α.act_add, A.add_left_neg, h0]
        have h2 := congrArg (fun t => A.add (A.neg (α.act g a)) t) h1
        rw [← A.add_assoc, A.add_comm (A.neg (α.act g a)), A.add_assoc, A.add_left_neg,
          A.add_comm _ A.zero, A.zero_add, A.add_comm _ A.zero, A.zero_add] at h2
        exact h2
    rw [c.cocycle g h, neg_add, act_neg]

/-- The zero 1-cocycle. -/
def cocycle1Zero (G : FiniteGrp) (A : AbGrp) (α : GrpAction G A) : Cocycle1 G A α where
  toFun _ := A.zero
  cocycle g _ := by
    have h0 : α.act g A.zero = A.zero := by
      have hz := α.act_add g A.zero A.zero
      rw [A.zero_add] at hz
      have h2 := congrArg (fun t => A.add (A.neg (α.act g A.zero)) t) hz
      rw [A.add_left_neg, ← A.add_assoc, A.add_left_neg, A.zero_add] at h2
      exact h2.symm
    rw [h0, A.zero_add]

/-- The first group cohomology $H^1(\Delta, A) = Z^1(\Delta, A) / B^1(\Delta, A)$
as an abelian group. -/
def H1 (G : FiniteGrp) (A : AbGrp) (α : GrpAction G A) : AbGrp :=
  have neg_add : ∀ x y : A.carrier, A.neg (A.add x y) = A.add (A.neg x) (A.neg y) := fun x y => by
    have h1 : A.add (A.add (A.neg x) (A.neg y)) (A.add x y) = A.zero := by
      rw [A.add_assoc, ← A.add_assoc (A.neg y) x y, A.add_comm (A.neg y) x, A.add_assoc x,
        A.add_left_neg, A.add_comm x A.zero, A.zero_add, A.add_left_neg]
    have h2 := congrArg (fun t => A.add (A.neg (A.add x y)) t) h1
    rw [← A.add_assoc, A.add_comm (A.neg (A.add x y)), A.add_assoc, A.add_left_neg,
      A.add_comm _ A.zero, A.zero_add, A.add_comm _ A.zero, A.zero_add] at h2
    exact h2.symm
  have act_neg : ∀ (g : G.carrier) (a : A.carrier), α.act g (A.neg a) = A.neg (α.act g a) :=
    fun g a => by
      have h0 : α.act g A.zero = A.zero := by
        have hz := α.act_add g A.zero A.zero
        rw [A.zero_add] at hz
        have h2 := congrArg (fun t => A.add (A.neg (α.act g A.zero)) t) hz
        rw [A.add_left_neg, ← A.add_assoc, A.add_left_neg, A.zero_add] at h2
        exact h2.symm
      have h1 : A.add (α.act g (A.neg a)) (α.act g a) = A.zero := by
        rw [← α.act_add, A.add_left_neg, h0]
      have h2 := congrArg (fun t => A.add (A.neg (α.act g a)) t) h1
      rw [← A.add_assoc, A.add_comm (A.neg (α.act g a)), A.add_assoc, A.add_left_neg,
        A.add_comm _ A.zero, A.zero_add, A.add_comm _ A.zero, A.zero_add] at h2
      exact h2
  { carrier := Quot (CoboundaryRel G A α)
    zero := Quot.mk (CoboundaryRel G A α) (cocycle1Zero G A α)
    add := Quot.lift
      (fun c1 => Quot.lift (fun c2 => Quot.mk (CoboundaryRel G A α) (cocycle1Add G A α c1 c2))
        (fun x1 x2 h => by
          apply Quot.sound
          rcases h with ⟨a, ha⟩
          refine ⟨a, fun g => ?_⟩
          dsimp only [cocycle1Add]
          rw [neg_add, A.add_assoc, ← A.add_assoc (x1.toFun g),
            A.add_comm (x1.toFun g) (A.neg (c1.toFun g)), ← A.add_assoc, ← A.add_assoc,
            A.add_comm (c1.toFun g) (A.neg (c1.toFun g)), A.add_left_neg, A.zero_add]
          exact ha g))
      (fun x1 x2 h => funext fun c2 => by
        induction c2 using Quot.ind with | _ d =>
        apply Quot.sound
        rcases h with ⟨a, ha⟩
        refine ⟨a, fun g => ?_⟩
        dsimp only [cocycle1Add]
        rw [neg_add, A.add_assoc, ← A.add_assoc (d.toFun g),
          A.add_comm (d.toFun g) (A.neg (x2.toFun g)), A.add_assoc (A.neg (x2.toFun g)),
          A.add_comm (d.toFun g) (A.neg (d.toFun g)), A.add_left_neg,
          A.add_comm _ A.zero, A.zero_add]
        exact ha g)
    neg := Quot.lift (fun c => Quot.mk (CoboundaryRel G A α) (cocycle1Neg G A α c))
      (fun c1 c2 h => by
        apply Quot.sound
        rcases h with ⟨a, ha⟩
        refine ⟨A.neg a, fun g => ?_⟩
        dsimp only [cocycle1Neg]
        have h1 := congrArg A.neg (ha g)
        rw [neg_add, neg_add, ← act_neg] at h1
        exact h1)
    add_assoc := fun a b c => by
      induction a using Quot.ind with | _ x =>
      induction b using Quot.ind with | _ y =>
      induction c using Quot.ind with | _ z =>
      apply congrArg (Quot.mk (CoboundaryRel G A α))
      have h : (cocycle1Add G A α (cocycle1Add G A α x y) z).toFun =
          (cocycle1Add G A α x (cocycle1Add G A α y z)).toFun :=
        funext fun g => A.add_assoc _ _ _
      cases hc1 : cocycle1Add G A α (cocycle1Add G A α x y) z
      cases hc2 : cocycle1Add G A α x (cocycle1Add G A α y z)
      rw [hc1, hc2] at h; cases h; rfl
    add_comm := fun a b => by
      induction a using Quot.ind with | _ x =>
      induction b using Quot.ind with | _ y =>
      apply congrArg (Quot.mk (CoboundaryRel G A α))
      have h : (cocycle1Add G A α x y).toFun = (cocycle1Add G A α y x).toFun :=
        funext fun g => A.add_comm _ _
      cases hc1 : cocycle1Add G A α x y
      cases hc2 : cocycle1Add G A α y x
      rw [hc1, hc2] at h; cases h; rfl
    zero_add := fun a => by
      induction a using Quot.ind with | _ x =>
      apply congrArg (Quot.mk (CoboundaryRel G A α))
      have h : (cocycle1Add G A α (cocycle1Zero G A α) x).toFun = x.toFun :=
        funext fun g => A.zero_add _
      cases hc1 : cocycle1Add G A α (cocycle1Zero G A α) x
      cases x
      rw [hc1] at h; cases h; rfl
    add_left_neg := fun a => by
      induction a using Quot.ind with | _ x =>
      apply congrArg (Quot.mk (CoboundaryRel G A α))
      have h : (cocycle1Add G A α (cocycle1Neg G A α x) x).toFun = (cocycle1Zero G A α).toFun :=
        funext fun g => A.add_left_neg _
      cases hc1 : cocycle1Add G A α (cocycle1Neg G A α x) x
      cases hc2 : cocycle1Zero G A α
      rw [hc1, hc2] at h; cases h; rfl }

/-- The Greenberg-Vatsal Selmer setup for a prime $p$ and odd unramified-at-$p$
character $\psi$:
- `Delta` is the finite abelian Galois group $\mathrm{Gal}(F_\infty / \mathbb{Q}_\infty)$
  splitting $\psi$ and $\mu_p$, acting on $C = \mu_{p^\infty} \otimes \psi^{-1} \cong \mathbb{Q}_p/\mathbb{Z}_p$.
- `selmerQ` is the Greenberg Selmer group $S_C(\mathbb{Q}_\infty)$ as a $\Lambda$-module.
- `selmerF` is the Selmer group $S_C(F_\infty)$ over $F_\infty$.
- `X_F` is the classical Iwasawa module $X(F_\infty) = \mathrm{Gal}(L(F_\infty) / F_\infty)$.
- `unitPart` is the local/unit kernel in the Kummer sequence over $F_\infty$, whose
  $p$-torsion is finite.
- `res` and `infMap` encode the inflation-restriction sequence
  $0 \to \ker(\mathrm{res}) \to H^1(\Delta, C)$.
- `kummerUnit` and `kummerClass` encode the Kummer exact sequence
  $0 \to U_\infty \to S_C(F_\infty) \to \mathrm{Hom}(X(F_\infty), C)$. -/
structure GreenbergVatsalSetup (p : Nat) where
  Delta : FiniteGrp
  C_act : GrpAction Delta (pruferGrp p)
  selmerQ : LambdaMod
  selmerF : AbGrp
  X_F : LambdaMod
  unitPart : AbGrp
  unitPart_ptorsion_finite : IsFiniteType (PTorsion p unitPart)
  res : AbHom selmerQ.toAbGrp selmerF
  infMap : AbHom selmerQ.toAbGrp (H1 Delta (pruferGrp p) C_act)
  ker_res_inj : ∀ x : selmerQ.carrier,
    res.toFun x = selmerF.zero →
    infMap.toFun x = (H1 Delta (pruferGrp p) C_act).zero →
    x = selmerQ.zero
  kummerUnit : AbHom unitPart selmerF
  kummerUnit_inj : ∀ u : unitPart.carrier,
    kummerUnit.toFun u = selmerF.zero → u = unitPart.zero
  kummerClass : AbHom selmerF (pontryaginDual p X_F).toAbGrp
  kummer_exact : ∀ y : selmerF.carrier,
    kummerClass.toFun y = (pontryaginDual p X_F).zero →
    ∃ u : unitPart.carrier, kummerUnit.toFun u = y

/-- The concrete $\Lambda$-module $\Lambda / (p) \cong \mathbb{F}_p[[T]]$
of formal power series over $\mathbb{F}_p$, witnessing non-triviality of `HasMuZero`. -/
def lambdaModP (p : Nat) (hp : p ≥ 2) : LambdaMod where
  carrier := Nat → Fin p
  zero := fun _ => ⟨0, by omega⟩
  add f g := fun n => ⟨((f n).val + (g n).val) % p, Nat.mod_lt _ (by omega)⟩
  neg f := fun n => ⟨(p - (f n).val) % p, Nat.mod_lt _ (by omega)⟩
  add_assoc f g h := by
    funext n; apply Fin.ext
    change (((f n).val + (g n).val) % p + (h n).val) % p =
      ((f n).val + ((g n).val + (h n).val) % p) % p
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  add_comm f g := by
    funext n; apply Fin.ext
    change ((f n).val + (g n).val) % p = ((g n).val + (f n).val) % p
    rw [Nat.add_comm]
  zero_add f := by
    funext n; apply Fin.ext
    change (0 + (f n).val) % p = (f n).val
    rw [Nat.zero_add, Nat.mod_eq_of_lt (f n).isLt]
  add_left_neg f := by
    funext n; apply Fin.ext
    change ((p - (f n).val) % p + (f n).val) % p = 0
    rw [Nat.mod_add_mod, Nat.sub_add_cancel (Nat.le_of_lt (f n).isLt), Nat.mod_self]
  gamma f := fun n =>
    match n with
    | 0 => f 0
    | k + 1 => ⟨((f (k + 1)).val + (f k).val) % p, Nat.mod_lt _ (by omega)⟩
  gamma_add f g := by
    funext n
    cases n with
    | zero => rfl
    | succ k =>
      apply Fin.ext
      change (((f (k + 1)).val + (g (k + 1)).val) % p + ((f k).val + (g k).val) % p) % p =
        (((f (k + 1)).val + (f k).val) % p + ((g (k + 1)).val + (g k).val) % p) % p
      rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_mod_mod]
      have h : (f (k + 1)).val + (g (k + 1)).val + ((f k).val + (g k).val) =
          (f (k + 1)).val + (f k).val + ((g (k + 1)).val + (g k).val) := by omega
      rw [h]

/-- **Main Theorem (MathOverflow 421634 — Alternative Formulation of the
Ferrero-Washington Theorem)**:
For every prime $p$:
1. **Greenberg-Vatsal Implication**: For any Greenberg-Vatsal Selmer setup `S`,
   if the classical Iwasawa module $X(F_\infty)$ has $\mu$-invariant zero
   (`HasMuZero p S.X_F`), then the Pontryagin dual $S_C(\mathbb{Q}_\infty)^\wedge$
   of the Greenberg Selmer group has $\mu$-invariant zero.
2. **Exact Pontryagin Duality Criterion**: For any $\Lambda$-module $D$, if
   $D[p]$ is finite then $D^\wedge$ has $\mu$-invariant zero.
3. **Finiteness of $H^1(\Delta, C)[p]$**: For every finite group $\Delta$ acting
   on $C = \mathbb{Q}_p / \mathbb{Z}_p$, the $p$-torsion $H^1(\Delta, C)[p]$ is finite.
4. **Non-triviality of `HasMuZero`**: The $\Lambda$-module $\Lambda / (p) \cong \mathbb{F}_p[[T]]$
   does not have $\mu$-invariant zero. -/
theorem main :
    ∀ (p : Nat) (hp : IsPrimeNat p),
      (∀ S : GreenbergVatsalSetup p,
        HasMuZero p S.X_F → HasMuZero p (pontryaginDual p S.selmerQ)) ∧
      (∀ D : LambdaMod,
        IsFiniteType (PTorsion p D.toAbGrp) → HasMuZero p (pontryaginDual p D)) ∧
      (∀ (G : FiniteGrp) (α : GrpAction G (pruferGrp p)),
        IsFiniteType (PTorsion p (H1 G (pruferGrp p) α))) ∧
      (¬ HasMuZero p (lambdaModP p hp.1)) := by
  sorry

end OMA.S_mo_421634
