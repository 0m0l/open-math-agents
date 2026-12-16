import Mathlib.Init

/-!
# MathOverflow 345818: Chern classes of torsion-free sheaves

We formalize the complete affirmative resolution of MathOverflow 345818:

Given a smooth projective variety $X \hookrightarrow \mathbb{P}^N$ (represented via its
homogeneous coordinate ring $R$ with coordinate generators $x_0, \dots, x_N$) and the ideal
sheaf $\mathcal{I}_Z$ of a closed subvariety $Z \subseteq X$ of codimension $k$ whose first
$k - 1$ Chern classes vanish and whose $k$-th Chern class is $n[Z]$, there always exists a
torsion-free coherent $\mathcal{O}_X$-module $\mathcal{M}$ whose first $k - 1$ Chern classes
vanish and whose $k$-th Chern class is $(-n)[Z]$ (in fact, $c(\mathcal{M}) = c(\mathcal{I}_Z)^{-1}$
in the Chow ring $A^*(X)$).

The construction proceeds in four parts:
1. **Euler/Veronese locally free inverse of $\mathcal{O}_X(-d)$**:
   For every twist $d \in \mathbb{N}$, the saturated quotient module
   $Q_d := R^{\oplus(N+1)} / K_d$ (where $K_d = \{v \mid \forall i,j,\, v_i x_j^d = v_j x_i^d\}$)
   is globally torsion-free over $R$, its localization $(Q_d)_{x_j}$ on every standard affine
   chart $D_+(x_j)$ ($x_j \neq 0$) is free of rank $N$ over $R[x_j^{-1}]$, and its total Chern
   class in any truncated graded Chow ring $(A, h)$ satisfies $c(Q_d) \cdot (1 - d h) = 1$.
2. **Universal existence of the opposite-sign torsion-free sheaf**:
   Given any finite twisted-free resolution $0 \to F_m \to \dots \to F_0 \xrightarrow{\pi} I \to 0$
   with $F_0 = \bigoplus_{j=1}^r R(-d_j)$ and $c_1(I) = \dots = c_{k-1}(I) = 0$, $c_k(I) = n \cdot z$,
   the explicit direct sum $M := \ker(\pi) \oplus \bigoplus_{j=1}^r Q_{d_j}$ is globally
   torsion-free over $R$, satisfies $c(M) \cdot c(I) = 1$, has $c_i(M) = 0$ for all $1 \le i < k$,
   and has $c_k(M) = (-n) \cdot z$.
3. **General Chern series inversion**:
   In any truncated $\mathbb{N}$-graded commutative ring $A$ of dimension $D$, every element $c$
   with $c_0 = 1$ has a unique multiplicative inverse $c^{-1}$; if $c_i = 0$ for all $1 \le i < k$,
   then $(c^{-1})_i = 0$ for all $1 \le i < k$ and $(c^{-1})_k = -c_k$.
4. **Concrete instantiation on $\mathbb{P}^N$ ($N \ge 2$)**:
   In the concrete Chow ring $A^*(\mathbb{P}^N) = \mathbb{Z}[h]/(h^{N+1})$, the Koszul resolution
   of a codimension-2 linear subspace $Z = V(x_0, x_1)$ gives $c_1(\mathcal{I}_Z) = 0$ and
   $c_2(\mathcal{I}_Z) = +h^2$, while the constructed torsion-free sheaf
   $\mathcal{M} = \mathcal{O}(-2) \oplus Q_1^{\oplus 2}$ gives $c_1(\mathcal{M}) = 0$ and
   $c_2(\mathcal{M}) = -h^2$.
-/

namespace OMA.S_mo_345818

/-! ## Section 1: Commutative rings, domains, and modules -/

structure CRing where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

def IsDomain (R : CRing) : Prop :=
  R.one ≠ R.zero ∧ ∀ a b : R.Carrier, R.mul a b = R.zero → a = R.zero ∨ b = R.zero

def rpow (R : CRing) (a : R.Carrier) : Nat → R.Carrier
  | 0 => R.one
  | n + 1 => R.mul (rpow R a n) a

def natSmul (R : CRing) : Nat → R.Carrier → R.Carrier
  | 0, _ => R.zero
  | n + 1, a => R.add (natSmul R n a) a

def intSmul (R : CRing) : Int → R.Carrier → R.Carrier
  | Int.ofNat n, a => natSmul R n a
  | Int.negSucc n, a => R.neg (natSmul R (n + 1) a)

def finSum (R : CRing) : (n : Nat) → (Fin n → R.Carrier) → R.Carrier
  | 0, _ => R.zero
  | n + 1, f => R.add (finSum R n (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) (f ⟨n, Nat.lt_succ_self n⟩)

def finSumInt : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => finSumInt n (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) + f ⟨n, Nat.lt_succ_self n⟩

structure RMod (R : CRing) where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : R.Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a
  smul_add : ∀ r a b, smul r (add a b) = add (smul r a) (smul r b)
  add_smul : ∀ r s a, smul (R.add r s) a = add (smul r a) (smul s a)
  mul_smul : ∀ r s a, smul (R.mul r s) a = smul r (smul s a)
  one_smul : ∀ a, smul R.one a = a

def IsTorsionFree (R : CRing) (M : RMod R) : Prop :=
  ∀ r : R.Carrier, ∀ m : M.Carrier, r ≠ R.zero → M.smul r m = M.zero → m = M.zero

structure RModHom (R : CRing) (M N : RMod R) where
  toFun : M.Carrier → N.Carrier
  map_add : ∀ a b, toFun (M.add a b) = N.add (toFun a) (toFun b)
  map_smul : ∀ r a, toFun (M.smul r a) = N.smul r (toFun a)

structure RModIso (R : CRing) (M N : RMod R) where
  toHom : RModHom R M N
  invHom : RModHom R N M
  left_inv : ∀ x, invHom.toFun (toHom.toFun x) = x
  right_inv : ∀ y, toHom.toFun (invHom.toFun y) = y

def freeMod (R : CRing) (r : Nat) : RMod R where
  Carrier := Fin r → R.Carrier
  zero := fun _ => R.zero
  add := fun u v i => R.add (u i) (v i)
  neg := fun u i => R.neg (u i)
  smul := fun c u i => R.mul c (u i)
  add_assoc := fun u v w => funext fun i => R.add_assoc (u i) (v i) (w i)
  zero_add := fun u => funext fun i => R.zero_add (u i)
  add_left_neg := fun u => funext fun i => R.add_left_neg (u i)
  add_comm := fun u v => funext fun i => R.add_comm (u i) (v i)
  smul_add := fun c u v => funext fun i => R.left_distrib c (u i) (v i)
  add_smul := fun c d u => funext fun i => by
    rw [R.mul_comm (R.add c d), R.left_distrib, R.mul_comm (u i) c, R.mul_comm (u i) d]
  mul_smul := fun c d u => funext fun i => R.mul_assoc c d (u i)
  one_smul := fun u => funext fun i => R.one_mul (u i)

def directSum (R : CRing) (M N : RMod R) : RMod R where
  Carrier := M.Carrier × N.Carrier
  zero := (M.zero, N.zero)
  add := fun u v => (M.add u.1 v.1, N.add u.2 v.2)
  neg := fun u => (M.neg u.1, N.neg u.2)
  smul := fun c u => (M.smul c u.1, N.smul c u.2)
  add_assoc := fun u v w => Prod.ext (M.add_assoc u.1 v.1 w.1) (N.add_assoc u.2 v.2 w.2)
  zero_add := fun u => Prod.ext (M.zero_add u.1) (N.zero_add u.2)
  add_left_neg := fun u => Prod.ext (M.add_left_neg u.1) (N.add_left_neg u.2)
  add_comm := fun u v => Prod.ext (M.add_comm u.1 v.1) (N.add_comm u.2 v.2)
  smul_add := fun c u v => Prod.ext (M.smul_add c u.1 v.1) (N.smul_add c u.2 v.2)
  add_smul := fun c d u => Prod.ext (M.add_smul c d u.1) (N.add_smul c d u.2)
  mul_smul := fun c d u => Prod.ext (M.mul_smul c d u.1) (N.mul_smul c d u.2)
  one_smul := fun u => Prod.ext (M.one_smul u.1) (N.one_smul u.2)

def listDirectSum (R : CRing) : List (RMod R) → RMod R
  | [] => freeMod R 0
  | M :: rest => directSum R M (listDirectSum R rest)

def kerMod (R : CRing) {M N : RMod R} (f : RModHom R M N) : RMod R where
  Carrier := { m : M.Carrier // f.toFun m = N.zero }
  zero := ⟨M.zero, by
    have h := f.map_add M.zero M.zero
    rw [M.zero_add] at h
    have h2 := congrArg (N.add (N.neg (f.toFun M.zero))) h
    rw [N.add_left_neg, ← N.add_assoc, N.add_left_neg, N.zero_add] at h2
    exact h2.symm⟩
  add := fun u v => ⟨M.add u.1 v.1, by rw [f.map_add, u.2, v.2, N.zero_add]⟩
  neg := fun u => ⟨M.neg u.1, by
    have h0 : f.toFun M.zero = N.zero := by
      have h := f.map_add M.zero M.zero
      rw [M.zero_add] at h
      have h2 := congrArg (N.add (N.neg (f.toFun M.zero))) h
      rw [N.add_left_neg, ← N.add_assoc, N.add_left_neg, N.zero_add] at h2
      exact h2.symm
    have h1 := f.map_add (M.neg u.1) u.1
    rw [M.add_left_neg, h0, u.2, N.add_comm, N.zero_add] at h1
    exact h1.symm⟩
  smul := fun c u => ⟨M.smul c u.1, by
    rw [f.map_smul, u.2]
    have h := N.smul_add c N.zero N.zero
    rw [N.zero_add] at h
    have h2 := congrArg (N.add (N.neg (N.smul c N.zero))) h
    rw [N.add_left_neg, ← N.add_assoc, N.add_left_neg, N.zero_add] at h2
    exact h2.symm⟩
  add_assoc := fun u v w => Subtype.ext (M.add_assoc u.1 v.1 w.1)
  zero_add := fun u => Subtype.ext (M.zero_add u.1)
  add_left_neg := fun u => Subtype.ext (M.add_left_neg u.1)
  add_comm := fun u v => Subtype.ext (M.add_comm u.1 v.1)
  smul_add := fun c u v => Subtype.ext (M.smul_add c u.1 v.1)
  add_smul := fun c d u => Subtype.ext (M.add_smul c d u.1)
  mul_smul := fun c d u => Subtype.ext (M.mul_smul c d u.1)
  one_smul := fun u => Subtype.ext (M.one_smul u.1)

/-! ## Section 2: Projective coordinate rings and Euler/Veronese quotients -/

structure ProjCoordRing (N : Nat) where
  ring : CRing
  isDomain : IsDomain ring
  coord : Fin (N + 1) → ring.Carrier
  hasNonzeroCoord : ∃ j : Fin (N + 1), coord j ≠ ring.zero

def eulerSatProp {N : Nat} (X : ProjCoordRing N) (d : Nat)
    (v : Fin (N + 1) → X.ring.Carrier) : Prop :=
  ∀ i j : Fin (N + 1),
    X.ring.mul (v i) (rpow X.ring (X.coord j) d) =
    X.ring.mul (v j) (rpow X.ring (X.coord i) d)

def eulerRel {N : Nat} (X : ProjCoordRing N) (d : Nat)
    (v w : Fin (N + 1) → X.ring.Carrier) : Prop :=
  eulerSatProp X d (fun i => X.ring.add (v i) (X.ring.neg (w i)))

def eulerSetoid {N : Nat} (X : ProjCoordRing N) (d : Nat) :
    Setoid (Fin (N + 1) → X.ring.Carrier) :=
  let R := X.ring
  have hadd_zero : ∀ a, R.add a R.zero = a := fun a => by rw [R.add_comm, R.zero_add]
  have hadd_rneg : ∀ a, R.add a (R.neg a) = R.zero := fun a => by rw [R.add_comm, R.add_left_neg]
  have hneg_eq : ∀ a b, R.add a b = R.zero → b = R.neg a := fun a b h => by
    have h2 := congrArg (R.add (R.neg a)) h
    rw [← R.add_assoc, R.add_left_neg, R.zero_add, hadd_zero] at h2
    exact h2
  have hmul_zero : ∀ a, R.mul a R.zero = R.zero := fun a => by
    have h := R.left_distrib a R.zero R.zero
    rw [R.zero_add] at h
    have h2 := congrArg (R.add (R.neg (R.mul a R.zero))) h
    rw [R.add_left_neg, ← R.add_assoc, R.add_left_neg, R.zero_add] at h2
    exact h2.symm
  have hzero_mul : ∀ a, R.mul R.zero a = R.zero := fun a => by rw [R.mul_comm, hmul_zero]
  have hrd : ∀ a b c, R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := fun a b c => by
    rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]
  have hneg_mul : ∀ a b, R.mul (R.neg a) b = R.neg (R.mul a b) := fun a b => by
    apply hneg_eq; rw [← hrd, hadd_rneg, hzero_mul]
  have hsub_anti : ∀ a b, R.add b (R.neg a) = R.neg (R.add a (R.neg b)) := fun a b => by
    apply hneg_eq
    rw [R.add_assoc, ← R.add_assoc (R.neg b) b, R.add_left_neg, R.zero_add, hadd_rneg]
  { r := eulerRel X d
    iseqv := {
      refl := fun v i j => by
        dsimp only [eulerRel, eulerSatProp]
        rw [hadd_rneg, hadd_rneg, hzero_mul, hzero_mul]
      symm := fun {v w} h i j => by
        dsimp only [eulerRel, eulerSatProp]
        rw [hsub_anti (v i) (w i), hsub_anti (v j) (w j), hneg_mul, hneg_mul, h i j]
      trans := fun {u v w} h1 h2 i j => by
        dsimp only [eulerRel, eulerSatProp]
        have hadd : ∀ a b c, R.add (R.add a (R.neg b)) (R.add b (R.neg c)) = R.add a (R.neg c) :=
          fun a b c => by
            rw [R.add_assoc, ← R.add_assoc (R.neg b) b, R.add_left_neg, R.zero_add]
        rw [← hadd (u i) (v i) (w i), ← hadd (u j) (v j) (w j),
            hrd (R.add (u i) (R.neg (v i))), hrd (R.add (u j) (R.neg (v j)))]
        exact congr (congrArg R.add (h1 i j)) (h2 i j)
    } }

def eulerQuotMod {N : Nat} (X : ProjCoordRing N) (d : Nat) : RMod X.ring :=
  let R := X.ring
  have hadd_zero : ∀ a, R.add a R.zero = a := fun a => by rw [R.add_comm, R.zero_add]
  have hadd_rneg : ∀ a, R.add a (R.neg a) = R.zero := fun a => by rw [R.add_comm, R.add_left_neg]
  have hneg_eq : ∀ a b, R.add a b = R.zero → b = R.neg a := fun a b h => by
    have h2 := congrArg (R.add (R.neg a)) h
    rw [← R.add_assoc, R.add_left_neg, R.zero_add, hadd_zero] at h2
    exact h2
  have hmul_zero : ∀ a, R.mul a R.zero = R.zero := fun a => by
    have h := R.left_distrib a R.zero R.zero
    rw [R.zero_add] at h
    have h2 := congrArg (R.add (R.neg (R.mul a R.zero))) h
    rw [R.add_left_neg, ← R.add_assoc, R.add_left_neg, R.zero_add] at h2
    exact h2.symm
  have hzero_mul : ∀ a, R.mul R.zero a = R.zero := fun a => by rw [R.mul_comm, hmul_zero]
  have hrd : ∀ a b c, R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := fun a b c => by
    rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]
  have hmul_neg : ∀ a b, R.mul a (R.neg b) = R.neg (R.mul a b) := fun a b => by
    apply hneg_eq; rw [← R.left_distrib, hadd_rneg, hmul_zero]
  have hneg_mul : ∀ a b, R.mul (R.neg a) b = R.neg (R.mul a b) := fun a b => by
    apply hneg_eq; rw [← hrd, hadd_rneg, hzero_mul]
  have hneg_add : ∀ a b, R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := fun a b => by
    symm; apply hneg_eq
    rw [R.add_assoc, R.add_comm b, R.add_assoc, R.add_left_neg, hadd_zero, hadd_rneg]
  have hneg_neg : ∀ a, R.neg (R.neg a) = a := fun a => (hneg_eq (R.neg a) a (R.add_left_neg a)).symm
  have hsub_anti : ∀ a b, R.add b (R.neg a) = R.neg (R.add a (R.neg b)) := fun a b => by
    apply hneg_eq
    rw [R.add_assoc, ← R.add_assoc (R.neg b) b, R.add_left_neg, R.zero_add, hadd_rneg]
  { Carrier := Quotient (eulerSetoid X d)
    zero := Quotient.mk (eulerSetoid X d) (fun _ => R.zero)
    add := Quotient.lift₂
      (fun v w => Quotient.mk (eulerSetoid X d) (fun i => R.add (v i) (w i)))
      (fun v₁ w₁ v₂ w₂ hv hw => Quotient.sound fun i j => by
        dsimp only [eulerRel, eulerSatProp]
        have hrearr : ∀ a b c d', R.add (R.add a b) (R.neg (R.add c d')) =
            R.add (R.add a (R.neg c)) (R.add b (R.neg d')) := fun a b c d' => by
          rw [hneg_add, R.add_assoc, ← R.add_assoc b (R.neg c),
              R.add_comm b (R.neg c), R.add_assoc (R.neg c) b, ← R.add_assoc a (R.neg c)]
        rw [hrearr, hrearr,
            hrd (R.add (v₁ i) (R.neg (v₂ i))), hrd (R.add (v₁ j) (R.neg (v₂ j)))]
        exact congr (congrArg R.add (hv i j)) (hw i j))
    neg := Quotient.lift
      (fun v => Quotient.mk (eulerSetoid X d) (fun i => R.neg (v i)))
      (fun v w h => Quotient.sound fun i j => by
        dsimp only [eulerRel, eulerSatProp]
        have hsub : ∀ a b, R.add (R.neg a) (R.neg (R.neg b)) = R.neg (R.add a (R.neg b)) :=
          fun a b => by rw [hneg_neg, R.add_comm, hsub_anti]
        rw [hsub, hsub, hneg_mul, hneg_mul, h i j])
    smul := fun c => Quotient.lift
      (fun v => Quotient.mk (eulerSetoid X d) (fun i => R.mul c (v i)))
      (fun v w h => Quotient.sound fun i j => by
        dsimp only [eulerRel, eulerSatProp]
        rw [← hmul_neg, ← R.left_distrib, ← hmul_neg, ← R.left_distrib,
            R.mul_assoc, R.mul_assoc, h i j])
    add_assoc := fun a b c => Quotient.inductionOn₃ a b c fun u v w =>
      congrArg (Quotient.mk (eulerSetoid X d)) (funext fun i => R.add_assoc (u i) (v i) (w i))
    zero_add := fun a => Quotient.inductionOn a fun u =>
      congrArg (Quotient.mk (eulerSetoid X d)) (funext fun i => R.zero_add (u i))
    add_left_neg := fun a => Quotient.inductionOn a fun u =>
      congrArg (Quotient.mk (eulerSetoid X d)) (funext fun i => R.add_left_neg (u i))
    add_comm := fun a b => Quotient.inductionOn₂ a b fun u v =>
      congrArg (Quotient.mk (eulerSetoid X d)) (funext fun i => R.add_comm (u i) (v i))
    smul_add := fun c a b => Quotient.inductionOn₂ a b fun u v =>
      congrArg (Quotient.mk (eulerSetoid X d)) (funext fun i => R.left_distrib c (u i) (v i))
    add_smul := fun c₁ c₂ a => Quotient.inductionOn a fun u =>
      congrArg (Quotient.mk (eulerSetoid X d)) (funext fun i => hrd c₁ c₂ (u i))
    mul_smul := fun c₁ c₂ a => Quotient.inductionOn a fun u =>
      congrArg (Quotient.mk (eulerSetoid X d)) (funext fun i => R.mul_assoc c₁ c₂ (u i))
    one_smul := fun a => Quotient.inductionOn a fun u =>
      congrArg (Quotient.mk (eulerSetoid X d)) (funext fun i => R.one_mul (u i)) }

/-! ## Section 3: Localization at a nonzero element (affine chart $D_+(x_j)$) -/

def locRingRel (R : CRing) (s : R.Carrier) (p q : R.Carrier × Nat) : Prop :=
  R.mul p.1 (rpow R s q.2) = R.mul q.1 (rpow R s p.2)

def locRingSetoid (R : CRing) (hdom : IsDomain R) (s : R.Carrier) (hs : s ≠ R.zero) :
    Setoid (R.Carrier × Nat) :=
  have hadd_zero : ∀ a, R.add a R.zero = a := fun a => by rw [R.add_comm, R.zero_add]
  have hadd_rneg : ∀ a, R.add a (R.neg a) = R.zero := fun a => by rw [R.add_comm, R.add_left_neg]
  have hneg_eq : ∀ a b, R.add a b = R.zero → b = R.neg a := fun a b h => by
    have h2 := congrArg (R.add (R.neg a)) h
    rw [← R.add_assoc, R.add_left_neg, R.zero_add, hadd_zero] at h2
    exact h2
  have hmul_zero : ∀ a, R.mul a R.zero = R.zero := fun a => by
    have h := R.left_distrib a R.zero R.zero
    rw [R.zero_add] at h
    have h2 := congrArg (R.add (R.neg (R.mul a R.zero))) h
    rw [R.add_left_neg, ← R.add_assoc, R.add_left_neg, R.zero_add] at h2
    exact h2.symm
  have hzero_mul : ∀ a, R.mul R.zero a = R.zero := fun a => by rw [R.mul_comm, hmul_zero]
  have hrd : ∀ a b c, R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := fun a b c => by
    rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]
  have hneg_mul : ∀ a b, R.mul (R.neg a) b = R.neg (R.mul a b) := fun a b => by
    apply hneg_eq; rw [← hrd, hadd_rneg, hzero_mul]
  have hrpow_ne : ∀ n : Nat, rpow R s n ≠ R.zero := by
    intro n
    induction n with
    | zero => exact hdom.1
    | succ n ih =>
      intro h
      cases hdom.2 _ _ h with
      | inl h1 => exact ih h1
      | inr h2 => exact hs h2
  { r := locRingRel R s
    iseqv := {
      refl := fun _ => rfl
      symm := fun h => h.symm
      trans := fun {p q r'} h1 h2 => by
        have hmul : R.mul (R.mul p.1 (rpow R s r'.2)) (rpow R s q.2) =
            R.mul (R.mul r'.1 (rpow R s p.2)) (rpow R s q.2) := by
          calc R.mul (R.mul p.1 (rpow R s r'.2)) (rpow R s q.2)
              = R.mul (R.mul p.1 (rpow R s q.2)) (rpow R s r'.2) := by
                  rw [R.mul_assoc, R.mul_comm (rpow R s r'.2), ← R.mul_assoc]
            _ = R.mul (R.mul q.1 (rpow R s p.2)) (rpow R s r'.2) := by rw [h1]
            _ = R.mul (R.mul q.1 (rpow R s r'.2)) (rpow R s p.2) := by
                  rw [R.mul_assoc, R.mul_comm (rpow R s p.2), ← R.mul_assoc]
            _ = R.mul (R.mul r'.1 (rpow R s q.2)) (rpow R s p.2) := by rw [h2]
            _ = R.mul (R.mul r'.1 (rpow R s p.2)) (rpow R s q.2) := by
                  rw [R.mul_assoc, R.mul_comm (rpow R s q.2), ← R.mul_assoc]
        have hdiff : R.mul (R.add (R.mul p.1 (rpow R s r'.2)) (R.neg (R.mul r'.1 (rpow R s p.2))))
            (rpow R s q.2) = R.zero := by
          rw [hrd, hneg_mul, hmul, hadd_rneg]
        cases hdom.2 _ _ hdiff with
        | inr hz => exact False.elim (hrpow_ne q.2 hz)
        | inl h0 =>
          have h3 := congrArg (R.add (R.mul r'.1 (rpow R s p.2))) h0
          rw [R.add_comm (R.mul r'.1 _), R.add_assoc, R.add_left_neg, hadd_zero, hadd_zero] at h3
          exact h3
    } }

def locRing (R : CRing) (hdom : IsDomain R) (s : R.Carrier) (hs : s ≠ R.zero) : CRing :=
  have hadd_zero : ∀ a, R.add a R.zero = a := fun a => by rw [R.add_comm, R.zero_add]
  have hadd_rneg : ∀ a, R.add a (R.neg a) = R.zero := fun a => by rw [R.add_comm, R.add_left_neg]
  have hneg_eq : ∀ a b, R.add a b = R.zero → b = R.neg a := fun a b h => by
    have h2 := congrArg (R.add (R.neg a)) h
    rw [← R.add_assoc, R.add_left_neg, R.zero_add, hadd_zero] at h2
    exact h2
  have hmul_zero : ∀ a, R.mul a R.zero = R.zero := fun a => by
    have h := R.left_distrib a R.zero R.zero
    rw [R.zero_add] at h
    have h2 := congrArg (R.add (R.neg (R.mul a R.zero))) h
    rw [R.add_left_neg, ← R.add_assoc, R.add_left_neg, R.zero_add] at h2
    exact h2.symm
  have hzero_mul : ∀ a, R.mul R.zero a = R.zero := fun a => by rw [R.mul_comm, hmul_zero]
  have hrd : ∀ a b c, R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := fun a b c => by
    rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]
  have hneg_mul : ∀ a b, R.mul (R.neg a) b = R.neg (R.mul a b) := fun a b => by
    apply hneg_eq; rw [← hrd, hadd_rneg, hzero_mul]
  have hrpow_add : ∀ m n : Nat, rpow R s (m + n) = R.mul (rpow R s m) (rpow R s n) := by
    intro m n
    induction n with
    | zero => rw [Nat.add_zero, rpow, R.mul_comm, R.one_mul]
    | succ n ih =>
      change rpow R s ((m + n) + 1) = R.mul (rpow R s m) (R.mul (rpow R s n) s)
      rw [rpow, ih, R.mul_assoc]
  { Carrier := Quotient (locRingSetoid R hdom s hs)
    zero := Quotient.mk (locRingSetoid R hdom s hs) (R.zero, 0)
    one := Quotient.mk (locRingSetoid R hdom s hs) (R.one, 0)
    add := Quotient.lift₂
      (fun p q => Quotient.mk (locRingSetoid R hdom s hs)
        (R.add (R.mul p.1 (rpow R s q.2)) (R.mul q.1 (rpow R s p.2)), p.2 + q.2))
      (fun p₁ q₁ p₂ q₂ hp hq => Quotient.sound (by
        show R.mul (R.add (R.mul p₁.1 (rpow R s q₁.2)) (R.mul q₁.1 (rpow R s p₁.2))) (rpow R s (p₂.2 + q₂.2)) =
             R.mul (R.add (R.mul p₂.1 (rpow R s q₂.2)) (R.mul q₂.1 (rpow R s p₂.2))) (rpow R s (p₁.2 + q₁.2))
        rw [hrd, hrd, hrpow_add, hrpow_add]
        have hL : R.mul (R.mul p₁.1 (rpow R s q₁.2)) (R.mul (rpow R s p₂.2) (rpow R s q₂.2)) =
            R.mul (R.mul p₂.1 (rpow R s q₂.2)) (R.mul (rpow R s p₁.2) (rpow R s q₁.2)) := by
          calc R.mul (R.mul p₁.1 (rpow R s q₁.2)) (R.mul (rpow R s p₂.2) (rpow R s q₂.2))
              = R.mul (R.mul p₁.1 (rpow R s p₂.2)) (R.mul (rpow R s q₁.2) (rpow R s q₂.2)) := by
                  rw [R.mul_assoc, ← R.mul_assoc (rpow R s q₁.2), R.mul_comm (rpow R s q₁.2) (rpow R s p₂.2),
                      R.mul_assoc (rpow R s p₂.2), ← R.mul_assoc p₁.1]
            _ = R.mul (R.mul p₂.1 (rpow R s p₁.2)) (R.mul (rpow R s q₁.2) (rpow R s q₂.2)) := by rw [hp]
            _ = R.mul (R.mul p₂.1 (rpow R s q₂.2)) (R.mul (rpow R s p₁.2) (rpow R s q₁.2)) := by
                  rw [R.mul_comm (rpow R s q₁.2), R.mul_assoc p₂.1, ← R.mul_assoc (rpow R s p₁.2),
                      R.mul_comm (rpow R s p₁.2) (rpow R s q₂.2), R.mul_assoc (rpow R s q₂.2),
                      ← R.mul_assoc p₂.1]
        have hR : R.mul (R.mul q₁.1 (rpow R s p₁.2)) (R.mul (rpow R s p₂.2) (rpow R s q₂.2)) =
            R.mul (R.mul q₂.1 (rpow R s p₂.2)) (R.mul (rpow R s p₁.2) (rpow R s q₁.2)) := by
          calc R.mul (R.mul q₁.1 (rpow R s p₁.2)) (R.mul (rpow R s p₂.2) (rpow R s q₂.2))
              = R.mul (R.mul q₁.1 (rpow R s q₂.2)) (R.mul (rpow R s p₁.2) (rpow R s p₂.2)) := by
                  rw [R.mul_comm (rpow R s p₂.2), R.mul_assoc q₁.1, ← R.mul_assoc (rpow R s p₁.2),
                      R.mul_comm (rpow R s p₁.2) (rpow R s q₂.2), R.mul_assoc (rpow R s q₂.2),
                      ← R.mul_assoc q₁.1]
            _ = R.mul (R.mul q₂.1 (rpow R s q₁.2)) (R.mul (rpow R s p₁.2) (rpow R s p₂.2)) := by rw [hq]
            _ = R.mul (R.mul q₂.1 (rpow R s p₂.2)) (R.mul (rpow R s p₁.2) (rpow R s q₁.2)) := by
                  rw [R.mul_comm (rpow R s p₁.2), R.mul_assoc q₂.1, ← R.mul_assoc (rpow R s q₁.2),
                      R.mul_comm (rpow R s q₁.2) (rpow R s p₂.2), R.mul_assoc (rpow R s p₂.2),
                      ← R.mul_assoc q₂.1, R.mul_comm (rpow R s q₁.2)]
        rw [hL, hR]))
    neg := Quotient.lift
      (fun p => Quotient.mk (locRingSetoid R hdom s hs) (R.neg p.1, p.2))
      (fun p q h => Quotient.sound (by
        show R.mul (R.neg p.1) (rpow R s q.2) = R.mul (R.neg q.1) (rpow R s p.2)
        rw [hneg_mul, hneg_mul, h]))
    mul := Quotient.lift₂
      (fun p q => Quotient.mk (locRingSetoid R hdom s hs) (R.mul p.1 q.1, p.2 + q.2))
      (fun p₁ q₁ p₂ q₂ hp hq => Quotient.sound (by
        show R.mul (R.mul p₁.1 q₁.1) (rpow R s (p₂.2 + q₂.2)) =
             R.mul (R.mul p₂.1 q₂.1) (rpow R s (p₁.2 + q₁.2))
        rw [hrpow_add, hrpow_add]
        calc R.mul (R.mul p₁.1 q₁.1) (R.mul (rpow R s p₂.2) (rpow R s q₂.2))
            = R.mul (R.mul p₁.1 (rpow R s p₂.2)) (R.mul q₁.1 (rpow R s q₂.2)) := by
                rw [R.mul_assoc, ← R.mul_assoc q₁.1, R.mul_comm q₁.1 (rpow R s p₂.2),
                    R.mul_assoc (rpow R s p₂.2), ← R.mul_assoc p₁.1]
          _ = R.mul (R.mul p₂.1 (rpow R s p₁.2)) (R.mul q₂.1 (rpow R s q₁.2)) := by rw [hp, hq]
          _ = R.mul (R.mul p₂.1 q₂.1) (R.mul (rpow R s p₁.2) (rpow R s q₁.2)) := by
                rw [R.mul_assoc, ← R.mul_assoc (rpow R s p₁.2), R.mul_comm (rpow R s p₁.2) q₂.1,
                    R.mul_assoc q₂.1, ← R.mul_assoc p₂.1]))
    add_assoc := fun a b c => Quotient.inductionOn₃ a b c fun p q r' => Quotient.sound (by
      show R.mul (R.add (R.mul (R.add (R.mul p.1 (rpow R s q.2)) (R.mul q.1 (rpow R s p.2))) (rpow R s r'.2))
                        (R.mul r'.1 (rpow R s (p.2 + q.2)))) (rpow R s (p.2 + (q.2 + r'.2))) =
           R.mul (R.add (R.mul p.1 (rpow R s (q.2 + r'.2)))
                        (R.mul (R.add (R.mul q.1 (rpow R s r'.2)) (R.mul r'.1 (rpow R s q.2))) (rpow R s p.2)))
                 (rpow R s ((p.2 + q.2) + r'.2))
      rw [Nat.add_assoc]
      apply congrArg (fun x => R.mul x (rpow R s (p.2 + (q.2 + r'.2))))
      rw [hrd, hrd, hrpow_add, hrpow_add, R.add_assoc]
      have h1 : R.mul (R.mul p.1 (rpow R s q.2)) (rpow R s r'.2) =
          R.mul p.1 (R.mul (rpow R s q.2) (rpow R s r'.2)) := R.mul_assoc _ _ _
      have h2 : R.mul (R.mul q.1 (rpow R s p.2)) (rpow R s r'.2) =
          R.mul (R.mul q.1 (rpow R s r'.2)) (rpow R s p.2) := by
        rw [R.mul_assoc, R.mul_comm (rpow R s p.2), ← R.mul_assoc]
      have h3 : R.mul r'.1 (R.mul (rpow R s p.2) (rpow R s q.2)) =
          R.mul (R.mul r'.1 (rpow R s q.2)) (rpow R s p.2) := by
        rw [R.mul_comm (rpow R s p.2), ← R.mul_assoc]
      rw [h1, h2, h3])
    zero_add := fun a => Quotient.inductionOn a fun p => Quotient.sound (by
      show R.mul (R.add (R.mul R.zero (rpow R s p.2)) (R.mul p.1 (rpow R s 0))) (rpow R s p.2) =
           R.mul p.1 (rpow R s (0 + p.2))
      rw [hzero_mul, R.zero_add, rpow, R.mul_comm p.1 R.one, R.one_mul, Nat.zero_add])
    add_left_neg := fun a => Quotient.inductionOn a fun p => Quotient.sound (by
      show R.mul (R.add (R.mul (R.neg p.1) (rpow R s p.2)) (R.mul p.1 (rpow R s p.2))) (rpow R s 0) =
           R.mul R.zero (rpow R s (p.2 + p.2))
      rw [← hrd, R.add_left_neg, hzero_mul, hzero_mul, hzero_mul])
    add_comm := fun a b => Quotient.inductionOn₂ a b fun p q => Quotient.sound (by
      show R.mul (R.add (R.mul p.1 (rpow R s q.2)) (R.mul q.1 (rpow R s p.2))) (rpow R s (q.2 + p.2)) =
           R.mul (R.add (R.mul q.1 (rpow R s p.2)) (R.mul p.1 (rpow R s q.2))) (rpow R s (p.2 + q.2))
      rw [R.add_comm, Nat.add_comm])
    mul_assoc := fun a b c => Quotient.inductionOn₃ a b c fun p q r' => Quotient.sound (by
      show R.mul (R.mul (R.mul p.1 q.1) r'.1) (rpow R s (p.2 + (q.2 + r'.2))) =
           R.mul (R.mul p.1 (R.mul q.1 r'.1)) (rpow R s ((p.2 + q.2) + r'.2))
      rw [R.mul_assoc p.1 q.1 r'.1, Nat.add_assoc])
    one_mul := fun a => Quotient.inductionOn a fun p => Quotient.sound (by
      show R.mul (R.mul R.one p.1) (rpow R s p.2) = R.mul p.1 (rpow R s (0 + p.2))
      rw [R.one_mul, Nat.zero_add])
    mul_comm := fun a b => Quotient.inductionOn₂ a b fun p q => Quotient.sound (by
      show R.mul (R.mul p.1 q.1) (rpow R s (q.2 + p.2)) = R.mul (R.mul q.1 p.1) (rpow R s (p.2 + q.2))
      rw [R.mul_comm p.1 q.1, Nat.add_comm])
    left_distrib := fun a b c => Quotient.inductionOn₃ a b c fun p q r' => Quotient.sound (by
      show R.mul (R.mul p.1 (R.add (R.mul q.1 (rpow R s r'.2)) (R.mul r'.1 (rpow R s q.2))))
                 (rpow R s ((p.2 + q.2) + (p.2 + r'.2))) =
           R.mul (R.add (R.mul (R.mul p.1 q.1) (rpow R s (p.2 + r'.2)))
                        (R.mul (R.mul p.1 r'.1) (rpow R s (p.2 + q.2))))
                 (rpow R s (p.2 + (q.2 + r'.2)))
      have hpow : (p.2 + q.2) + (p.2 + r'.2) = p.2 + (p.2 + (q.2 + r'.2)) := by omega
      rw [hpow, hrpow_add, ← R.mul_assoc]
      apply congrArg (fun x => R.mul x (rpow R s (p.2 + (q.2 + r'.2))))
      rw [R.left_distrib, hrd, hrpow_add, hrpow_add]
      have h1 : R.mul (R.mul p.1 (R.mul q.1 (rpow R s r'.2))) (rpow R s p.2) =
          R.mul (R.mul p.1 q.1) (R.mul (rpow R s p.2) (rpow R s r'.2)) := by
        rw [R.mul_assoc p.1, R.mul_assoc p.1, R.mul_assoc q.1, R.mul_comm (rpow R s r'.2),
            ← R.mul_assoc p.1 q.1]
      have h2 : R.mul (R.mul p.1 (R.mul r'.1 (rpow R s q.2))) (rpow R s p.2) =
          R.mul (R.mul p.1 r'.1) (R.mul (rpow R s p.2) (rpow R s q.2)) := by
        rw [R.mul_assoc p.1, R.mul_assoc p.1, R.mul_assoc r'.1, R.mul_comm (rpow R s q.2),
            ← R.mul_assoc p.1 r'.1]
      rw [h1, h2]) }

def locModRel (R : CRing) (s : R.Carrier) (M : RMod R) (p q : M.Carrier × Nat) : Prop :=
  M.smul (rpow R s q.2) p.1 = M.smul (rpow R s p.2) q.1

def locModSetoid (R : CRing) (hdom : IsDomain R) (s : R.Carrier) (hs : s ≠ R.zero)
    (M : RMod R) (htf : IsTorsionFree R M) : Setoid (M.Carrier × Nat) :=
  have hsmul_zero : ∀ c, M.smul c M.zero = M.zero := fun c => by
    have h := M.smul_add c M.zero M.zero
    rw [M.zero_add] at h
    have h2 := congrArg (M.add (M.neg (M.smul c M.zero))) h
    rw [M.add_left_neg, ← M.add_assoc, M.add_left_neg, M.zero_add] at h2
    exact h2.symm
  have hsmul_neg : ∀ c v, M.smul c (M.neg v) = M.neg (M.smul c v) := fun c v => by
    have h1 : M.add (M.smul c v) (M.smul c (M.neg v)) = M.zero := by
      rw [← M.smul_add, M.add_comm v, M.add_left_neg, hsmul_zero]
    have h2 := congrArg (M.add (M.neg (M.smul c v))) h1
    rw [← M.add_assoc, M.add_left_neg, M.zero_add, M.add_comm, M.zero_add] at h2
    exact h2
  have hrpow_ne : ∀ n : Nat, rpow R s n ≠ R.zero := by
    intro n
    induction n with
    | zero => exact hdom.1
    | succ n ih =>
      intro h
      cases hdom.2 _ _ h with
      | inl h1 => exact ih h1
      | inr h2 => exact hs h2
  { r := locModRel R s M
    iseqv := {
      refl := fun _ => rfl
      symm := fun h => h.symm
      trans := fun {p q r'} h1 h2 => by
        have hsm : M.smul (rpow R s q.2) (M.smul (rpow R s r'.2) p.1) =
            M.smul (rpow R s q.2) (M.smul (rpow R s p.2) r'.1) := by
          calc M.smul (rpow R s q.2) (M.smul (rpow R s r'.2) p.1)
              = M.smul (rpow R s r'.2) (M.smul (rpow R s q.2) p.1) := by
                  rw [← M.mul_smul, R.mul_comm, M.mul_smul]
            _ = M.smul (rpow R s r'.2) (M.smul (rpow R s p.2) q.1) := by rw [h1]
            _ = M.smul (rpow R s p.2) (M.smul (rpow R s r'.2) q.1) := by
                  rw [← M.mul_smul, R.mul_comm, M.mul_smul]
            _ = M.smul (rpow R s p.2) (M.smul (rpow R s q.2) r'.1) := by rw [h2]
            _ = M.smul (rpow R s q.2) (M.smul (rpow R s p.2) r'.1) := by
                  rw [← M.mul_smul, R.mul_comm, M.mul_smul]
        have hdiff : M.smul (rpow R s q.2)
            (M.add (M.smul (rpow R s r'.2) p.1) (M.neg (M.smul (rpow R s p.2) r'.1))) = M.zero := by
          rw [M.smul_add, hsmul_neg, hsm, M.add_comm, M.add_left_neg]
        have h0 := htf (rpow R s q.2) _ (hrpow_ne q.2) hdiff
        have h3 := congrArg (M.add (M.smul (rpow R s p.2) r'.1)) h0
        rw [M.add_comm (M.smul (rpow R s p.2) r'.1), M.add_assoc, M.add_left_neg, M.add_comm,
            M.zero_add, M.add_comm, M.zero_add] at h3
        exact h3
    } }

def locMod (R : CRing) (hdom : IsDomain R) (s : R.Carrier) (hs : s ≠ R.zero)
    (M : RMod R) (htf : IsTorsionFree R M) : RMod (locRing R hdom s hs) :=
  have hsmul_zero : ∀ c, M.smul c M.zero = M.zero := fun c => by
    have h := M.smul_add c M.zero M.zero
    rw [M.zero_add] at h
    have h2 := congrArg (M.add (M.neg (M.smul c M.zero))) h
    rw [M.add_left_neg, ← M.add_assoc, M.add_left_neg, M.zero_add] at h2
    exact h2.symm
  have hsmul_neg : ∀ c v, M.smul c (M.neg v) = M.neg (M.smul c v) := fun c v => by
    have h1 : M.add (M.smul c v) (M.smul c (M.neg v)) = M.zero := by
      rw [← M.smul_add, M.add_comm v, M.add_left_neg, hsmul_zero]
    have h2 := congrArg (M.add (M.neg (M.smul c v))) h1
    rw [← M.add_assoc, M.add_left_neg, M.zero_add, M.add_comm, M.zero_add] at h2
    exact h2
  have hrpow_add : ∀ m n : Nat, rpow R s (m + n) = R.mul (rpow R s m) (rpow R s n) := by
    intro m n
    induction n with
    | zero => rw [Nat.add_zero, rpow, R.mul_comm, R.one_mul]
    | succ n ih =>
      change rpow R s ((m + n) + 1) = R.mul (rpow R s m) (R.mul (rpow R s n) s)
      rw [rpow, ih, R.mul_assoc]
  { Carrier := Quotient (locModSetoid R hdom s hs M htf)
    zero := Quotient.mk (locModSetoid R hdom s hs M htf) (M.zero, 0)
    add := Quotient.lift₂
      (fun p q => Quotient.mk (locModSetoid R hdom s hs M htf)
        (M.add (M.smul (rpow R s q.2) p.1) (M.smul (rpow R s p.2) q.1), p.2 + q.2))
      (fun p₁ q₁ p₂ q₂ hp hq => Quotient.sound (by
        show M.smul (rpow R s (p₂.2 + q₂.2)) (M.add (M.smul (rpow R s q₁.2) p₁.1) (M.smul (rpow R s p₁.2) q₁.1)) =
             M.smul (rpow R s (p₁.2 + q₁.2)) (M.add (M.smul (rpow R s q₂.2) p₂.1) (M.smul (rpow R s p₂.2) q₂.1))
        rw [M.smul_add, M.smul_add, hrpow_add, hrpow_add]
        have hL : M.smul (R.mul (rpow R s p₂.2) (rpow R s q₂.2)) (M.smul (rpow R s q₁.2) p₁.1) =
            M.smul (R.mul (rpow R s p₁.2) (rpow R s q₁.2)) (M.smul (rpow R s q₂.2) p₂.1) := by
          calc M.smul (R.mul (rpow R s p₂.2) (rpow R s q₂.2)) (M.smul (rpow R s q₁.2) p₁.1)
              = M.smul (R.mul (rpow R s q₂.2) (rpow R s q₁.2)) (M.smul (rpow R s p₂.2) p₁.1) := by
                  rw [← M.mul_smul, ← M.mul_smul, R.mul_assoc (rpow R s p₂.2),
                      R.mul_comm (rpow R s p₂.2)]
            _ = M.smul (R.mul (rpow R s q₂.2) (rpow R s q₁.2)) (M.smul (rpow R s p₁.2) p₂.1) := by rw [hp]
            _ = M.smul (R.mul (rpow R s p₁.2) (rpow R s q₁.2)) (M.smul (rpow R s q₂.2) p₂.1) := by
                  rw [← M.mul_smul, ← M.mul_smul, R.mul_comm (rpow R s q₂.2),
                      R.mul_assoc (rpow R s q₁.2), R.mul_comm (rpow R s q₂.2) (rpow R s p₁.2),
                      ← R.mul_assoc (rpow R s q₁.2), R.mul_comm (rpow R s q₁.2) (rpow R s p₁.2)]
        have hR : M.smul (R.mul (rpow R s p₂.2) (rpow R s q₂.2)) (M.smul (rpow R s p₁.2) q₁.1) =
            M.smul (R.mul (rpow R s p₁.2) (rpow R s q₁.2)) (M.smul (rpow R s p₂.2) q₂.1) := by
          calc M.smul (R.mul (rpow R s p₂.2) (rpow R s q₂.2)) (M.smul (rpow R s p₁.2) q₁.1)
              = M.smul (R.mul (rpow R s p₂.2) (rpow R s p₁.2)) (M.smul (rpow R s q₂.2) q₁.1) := by
                  rw [M.mul_smul, ← M.mul_smul (rpow R s q₂.2), R.mul_comm (rpow R s q₂.2) (rpow R s p₁.2),
                      M.mul_smul, ← M.mul_smul (rpow R s p₂.2)]
            _ = M.smul (R.mul (rpow R s p₂.2) (rpow R s p₁.2)) (M.smul (rpow R s q₁.2) q₂.1) := by rw [hq]
            _ = M.smul (R.mul (rpow R s p₁.2) (rpow R s q₁.2)) (M.smul (rpow R s p₂.2) q₂.1) := by
                  rw [R.mul_comm (rpow R s p₂.2), M.mul_smul, ← M.mul_smul (rpow R s p₂.2),
                      R.mul_comm (rpow R s p₂.2) (rpow R s q₁.2), M.mul_smul, ← M.mul_smul (rpow R s p₁.2)]
        rw [hL, hR]))
    neg := Quotient.lift
      (fun p => Quotient.mk (locModSetoid R hdom s hs M htf) (M.neg p.1, p.2))
      (fun p q h => Quotient.sound (by
        show M.smul (rpow R s q.2) (M.neg p.1) = M.smul (rpow R s p.2) (M.neg q.1)
        rw [hsmul_neg, hsmul_neg, h]))
    smul := Quotient.lift₂
      (fun c p => Quotient.mk (locModSetoid R hdom s hs M htf) (M.smul c.1 p.1, c.2 + p.2))
      (fun c₁ p₁ c₂ p₂ hc hp => Quotient.sound (by
        show M.smul (rpow R s (c₂.2 + p₂.2)) (M.smul c₁.1 p₁.1) =
             M.smul (rpow R s (c₁.2 + p₁.2)) (M.smul c₂.1 p₂.1)
        rw [hrpow_add, hrpow_add]
        calc M.smul (R.mul (rpow R s c₂.2) (rpow R s p₂.2)) (M.smul c₁.1 p₁.1)
            = M.smul (R.mul c₁.1 (rpow R s c₂.2)) (M.smul (rpow R s p₂.2) p₁.1) := by
                rw [M.mul_smul, ← M.mul_smul (rpow R s p₂.2), R.mul_comm (rpow R s p₂.2) c₁.1,
                    M.mul_smul, ← M.mul_smul (rpow R s c₂.2), R.mul_comm (rpow R s c₂.2) c₁.1]
          _ = M.smul (R.mul c₂.1 (rpow R s c₁.2)) (M.smul (rpow R s p₁.2) p₂.1) := by rw [hc, hp]
          _ = M.smul (R.mul (rpow R s c₁.2) (rpow R s p₁.2)) (M.smul c₂.1 p₂.1) := by
                rw [R.mul_comm c₂.1, M.mul_smul, ← M.mul_smul c₂.1, R.mul_comm c₂.1 (rpow R s p₁.2),
                    M.mul_smul, ← M.mul_smul (rpow R s c₁.2)]))
    add_assoc := fun a b c => Quotient.inductionOn₃ a b c fun p q r' => Quotient.sound (by
      show M.smul (rpow R s (p.2 + (q.2 + r'.2)))
             (M.add (M.smul (rpow R s r'.2) (M.add (M.smul (rpow R s q.2) p.1) (M.smul (rpow R s p.2) q.1)))
                    (M.smul (rpow R s (p.2 + q.2)) r'.1)) =
           M.smul (rpow R s ((p.2 + q.2) + r'.2))
             (M.add (M.smul (rpow R s (q.2 + r'.2)) p.1)
                    (M.smul (rpow R s p.2) (M.add (M.smul (rpow R s r'.2) q.1) (M.smul (rpow R s q.2) r'.1))))
      rw [Nat.add_assoc]
      apply congrArg (M.smul (rpow R s (p.2 + (q.2 + r'.2))))
      rw [M.smul_add, M.smul_add, hrpow_add, hrpow_add, M.add_assoc]
      have h1 : M.smul (rpow R s r'.2) (M.smul (rpow R s q.2) p.1) =
          M.smul (R.mul (rpow R s q.2) (rpow R s r'.2)) p.1 := by
        rw [← M.mul_smul, R.mul_comm]
      have h2 : M.smul (rpow R s r'.2) (M.smul (rpow R s p.2) q.1) =
          M.smul (rpow R s p.2) (M.smul (rpow R s r'.2) q.1) := by
        rw [← M.mul_smul, R.mul_comm, M.mul_smul]
      have h3 : M.smul (R.mul (rpow R s p.2) (rpow R s q.2)) r'.1 =
          M.smul (rpow R s p.2) (M.smul (rpow R s q.2) r'.1) := M.mul_smul _ _ _
      rw [h1, h2, h3])
    zero_add := fun a => Quotient.inductionOn a fun p => Quotient.sound (by
      show M.smul (rpow R s p.2) (M.add (M.smul (rpow R s p.2) M.zero) (M.smul (rpow R s 0) p.1)) =
           M.smul (rpow R s (0 + p.2)) p.1
      rw [hsmul_zero, M.zero_add, rpow, M.one_smul, Nat.zero_add])
    add_left_neg := fun a => Quotient.inductionOn a fun p => Quotient.sound (by
      show M.smul (rpow R s 0) (M.add (M.smul (rpow R s p.2) (M.neg p.1)) (M.smul (rpow R s p.2) p.1)) =
           M.smul (rpow R s (p.2 + p.2)) M.zero
      rw [← M.smul_add, M.add_left_neg, hsmul_zero, hsmul_zero, hsmul_zero])
    add_comm := fun a b => Quotient.inductionOn₂ a b fun p q => Quotient.sound (by
      show M.smul (rpow R s (q.2 + p.2)) (M.add (M.smul (rpow R s q.2) p.1) (M.smul (rpow R s p.2) q.1)) =
           M.smul (rpow R s (p.2 + q.2)) (M.add (M.smul (rpow R s p.2) q.1) (M.smul (rpow R s q.2) p.1))
      rw [M.add_comm, Nat.add_comm])
    smul_add := fun c a b => Quotient.inductionOn₃ c a b fun r' p q => Quotient.sound (by
      show M.smul (rpow R s ((r'.2 + p.2) + (r'.2 + q.2)))
             (M.smul r'.1 (M.add (M.smul (rpow R s q.2) p.1) (M.smul (rpow R s p.2) q.1))) =
           M.smul (rpow R s (r'.2 + (p.2 + q.2)))
             (M.add (M.smul (rpow R s (r'.2 + q.2)) (M.smul r'.1 p.1))
                    (M.smul (rpow R s (r'.2 + p.2)) (M.smul r'.1 q.1)))
      have hpow : (r'.2 + p.2) + (r'.2 + q.2) = r'.2 + (r'.2 + (p.2 + q.2)) := by omega
      rw [hpow, hrpow_add, R.mul_comm (rpow R s r'.2), M.mul_smul]
      apply congrArg (M.smul (rpow R s (r'.2 + (p.2 + q.2))))
      rw [M.smul_add, M.smul_add, hrpow_add, hrpow_add]
      have h1 : M.smul (rpow R s r'.2) (M.smul r'.1 (M.smul (rpow R s q.2) p.1)) =
          M.smul (R.mul (rpow R s r'.2) (rpow R s q.2)) (M.smul r'.1 p.1) := by
        rw [M.mul_smul, ← M.mul_smul r'.1, R.mul_comm r'.1, M.mul_smul]
      have h2 : M.smul (rpow R s r'.2) (M.smul r'.1 (M.smul (rpow R s p.2) q.1)) =
          M.smul (R.mul (rpow R s r'.2) (rpow R s p.2)) (M.smul r'.1 q.1) := by
        rw [M.mul_smul, ← M.mul_smul r'.1, R.mul_comm r'.1, M.mul_smul]
      rw [h1, h2])
    add_smul := fun c₁ c₂ a => Quotient.inductionOn₃ c₁ c₂ a fun r₁ r₂ p => Quotient.sound (by
      show M.smul (rpow R s ((r₁.2 + p.2) + (r₂.2 + p.2)))
             (M.smul (R.add (R.mul r₁.1 (rpow R s r₂.2)) (R.mul r₂.1 (rpow R s r₁.2))) p.1) =
           M.smul (rpow R s ((r₁.2 + r₂.2) + p.2))
             (M.add (M.smul (rpow R s (r₂.2 + p.2)) (M.smul r₁.1 p.1))
                    (M.smul (rpow R s (r₁.2 + p.2)) (M.smul r₂.1 p.1)))
      have hpow : (r₁.2 + p.2) + (r₂.2 + p.2) = p.2 + ((r₁.2 + r₂.2) + p.2) := by omega
      rw [hpow, hrpow_add, R.mul_comm (rpow R s p.2), M.mul_smul]
      apply congrArg (M.smul (rpow R s ((r₁.2 + r₂.2) + p.2)))
      rw [M.add_smul, M.smul_add, hrpow_add, hrpow_add]
      have h1 : M.smul (rpow R s p.2) (M.smul (R.mul r₁.1 (rpow R s r₂.2)) p.1) =
          M.smul (R.mul (rpow R s r₂.2) (rpow R s p.2)) (M.smul r₁.1 p.1) := by
        rw [← M.mul_smul, ← M.mul_smul, R.mul_comm r₁.1 (rpow R s r₂.2), ← R.mul_assoc,
            R.mul_comm (rpow R s p.2) (rpow R s r₂.2)]
      have h2 : M.smul (rpow R s p.2) (M.smul (R.mul r₂.1 (rpow R s r₁.2)) p.1) =
          M.smul (R.mul (rpow R s r₁.2) (rpow R s p.2)) (M.smul r₂.1 p.1) := by
        rw [← M.mul_smul, ← M.mul_smul, R.mul_comm r₂.1 (rpow R s r₁.2), ← R.mul_assoc,
            R.mul_comm (rpow R s p.2) (rpow R s r₁.2)]
      rw [h1, h2])
    mul_smul := fun c₁ c₂ a => Quotient.inductionOn₃ c₁ c₂ a fun r₁ r₂ p => Quotient.sound (by
      show M.smul (rpow R s (r₁.2 + (r₂.2 + p.2))) (M.smul (R.mul r₁.1 r₂.1) p.1) =
           M.smul (rpow R s ((r₁.2 + r₂.2) + p.2)) (M.smul r₁.1 (M.smul r₂.1 p.1))
      rw [Nat.add_assoc, M.mul_smul])
    one_smul := fun a => Quotient.inductionOn a fun p => Quotient.sound (by
      show M.smul (rpow R s p.2) (M.smul R.one p.1) = M.smul (rpow R s (0 + p.2)) p.1
      rw [M.one_smul, Nat.zero_add]) }

/-! ## Section 4: Truncated graded rings, Chern series inversion, and Chow ring of $\mathbb{P}^N$ -/

structure TruncGradedRing (D : Nat) where
  ring : CRing
  proj : Nat → ring.Carrier → ring.Carrier
  ext_proj : ∀ a b, (∀ i, i ≤ D → proj i a = proj i b) → a = b
  proj_zero : ∀ i, proj i ring.zero = ring.zero
  proj_one_zero : proj 0 ring.one = ring.one
  proj_one_pos : ∀ i, 0 < i → proj i ring.one = ring.zero
  proj_add : ∀ i a b, proj i (ring.add a b) = ring.add (proj i a) (proj i b)
  proj_neg : ∀ i a, proj i (ring.neg a) = ring.neg (proj i a)
  proj_mul : ∀ i a b, i ≤ D →
    proj i (ring.mul a b) =
      finSum ring (i + 1) (fun j => ring.mul (proj j.1 a) (proj (i - j.1) b))
  proj_proj : ∀ i j a, proj i (proj j a) = if i = j then proj i a else ring.zero

def chernInvComp {D : Nat} (A : TruncGradedRing D) (c : A.ring.Carrier) :
    Nat → A.ring.Carrier
  | 0 => A.ring.one
  | n + 1 =>
    A.ring.neg
      (finSum A.ring (n + 1) (fun j =>
        A.ring.mul (A.proj (j.1 + 1) c) (chernInvComp A c (n - j.1))))

def chernInv {D : Nat} (A : TruncGradedRing D) (c : A.ring.Carrier) : A.ring.Carrier :=
  finSum A.ring (D + 1) (fun i => A.proj i.1 (chernInvComp A c i.1))

def IsDegOne {D : Nat} (A : TruncGradedRing D) (h : A.ring.Carrier) : Prop :=
  ∀ i, i ≠ 1 → A.proj i h = A.ring.zero

def twistChern {D : Nat} (A : TruncGradedRing D) (h : A.ring.Carrier) (d : Nat) :
    A.ring.Carrier :=
  A.ring.add A.ring.one (A.ring.neg (intSmul A.ring (Int.ofNat d) h))

def sumTwistChern {D : Nat} (A : TruncGradedRing D) (h : A.ring.Carrier) :
    List Nat → A.ring.Carrier
  | [] => A.ring.one
  | d :: ds => A.ring.mul (twistChern A h d) (sumTwistChern A h ds)

def resChern {D : Nat} (A : TruncGradedRing D) (h : A.ring.Carrier) :
    List (List Nat) → A.ring.Carrier
  | [] => A.ring.one
  | ds :: rest => A.ring.mul (sumTwistChern A h ds) (chernInv A (resChern A h rest))

def directSumRes : List (List Nat) → List (List Nat) → List (List Nat)
  | [], r₂ => r₂
  | r₁, [] => r₁
  | d₁ :: r₁, d₂ :: r₂ => (d₁ ++ d₂) :: directSumRes r₁ r₂

def eulerRes (N d : Nat) : List (List Nat) :=
  [List.replicate (N + 1) 0, [d]]

def listDirectSumRes : List (List (List Nat)) → List (List Nat)
  | [] => []
  | r :: rs => directSumRes r (listDirectSumRes rs)

def projSpaceChowCRing (N : Nat) : CRing :=
  have hcongr : ∀ (n : Nat) (a b : Fin n → Int), (∀ i, a i = b i) →
      finSumInt n a = finSumInt n b := by
    intro n; induction n with
    | zero => intro _ _ _; rfl
    | succ n ih =>
      intro a b h
      show finSumInt n (fun i => a ⟨i.1, _⟩) + a ⟨n, _⟩ =
           finSumInt n (fun i => b ⟨i.1, _⟩) + b ⟨n, _⟩
      rw [ih _ _ (fun i => h _), h]
  have hadd : ∀ (n : Nat) (a b : Fin n → Int),
      finSumInt n (fun i => a i + b i) = finSumInt n a + finSumInt n b := by
    intro n; induction n with
    | zero => intro _ _; rfl
    | succ n ih =>
      intro a b
      show finSumInt n (fun i => a ⟨i.1, _⟩ + b ⟨i.1, _⟩) + (a ⟨n, _⟩ + b ⟨n, _⟩) =
           (finSumInt n (fun i => a ⟨i.1, _⟩) + a ⟨n, _⟩) +
           (finSumInt n (fun i => b ⟨i.1, _⟩) + b ⟨n, _⟩)
      rw [ih]; omega
  have hmul_l : ∀ (n : Nat) (c : Int) (a : Fin n → Int),
      c * finSumInt n a = finSumInt n (fun i => c * a i) := by
    intro n; induction n with
    | zero => intro c _; exact Int.mul_zero c
    | succ n ih =>
      intro c a
      show c * (finSumInt n (fun i => a ⟨i.1, _⟩) + a ⟨n, _⟩) =
           finSumInt n (fun i => c * a ⟨i.1, _⟩) + c * a ⟨n, _⟩
      rw [Int.mul_add, ih]
  have hmul_r : ∀ (n : Nat) (a : Fin n → Int) (c : Int),
      finSumInt n a * c = finSumInt n (fun i => a i * c) := by
    intro n; induction n with
    | zero => intro _ c; exact Int.zero_mul c
    | succ n ih =>
      intro a c
      show (finSumInt n (fun i => a ⟨i.1, _⟩) + a ⟨n, _⟩) * c =
           finSumInt n (fun i => a ⟨i.1, _⟩ * c) + a ⟨n, _⟩ * c
      rw [Int.add_mul, ih]
  have hzero : ∀ (n : Nat) (a : Fin n → Int), (∀ i, a i = 0) → finSumInt n a = 0 := by
    intro n; induction n with
    | zero => intro _ _; rfl
    | succ n ih =>
      intro a ha
      show finSumInt n (fun i => a ⟨i.1, _⟩) + a ⟨n, _⟩ = 0
      rw [ih _ (fun i => ha _), ha, Int.zero_add]
  have hsingle : ∀ (n k : Nat) (hk : k < n) (g : Fin n → Int),
      (∀ j : Fin n, j.1 ≠ k → g j = 0) → finSumInt n g = g ⟨k, hk⟩ := by
    intro n; induction n with
    | zero => intro k hk; exact False.elim (Nat.not_lt_zero k hk)
    | succ n ih =>
      intro k hk g hg
      show finSumInt n (fun j => g ⟨j.1, _⟩) + g ⟨n, _⟩ = g ⟨k, hk⟩
      by_cases hkn : k = n
      · subst hkn
        rw [hzero k (fun j => g ⟨j.1, _⟩) (fun j => hg ⟨j.1, _⟩ (Nat.ne_of_lt j.2)), Int.zero_add]
      · have hlt : k < n := by omega
        rw [hg ⟨n, _⟩ (Ne.symm hkn), Int.add_zero]
        exact ih k hlt (fun j => g ⟨j.1, Nat.lt_succ_of_lt j.2⟩) (fun j hj => hg ⟨j.1, _⟩ hj)
  have hhead : ∀ (k : Nat) (b : Fin (k + 1) → Int),
      finSumInt (k + 1) b =
      b ⟨0, Nat.zero_lt_succ k⟩ + finSumInt k (fun i => b ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) := by
    intro k; induction k with
    | zero =>
      intro b; show (0 : Int) + b ⟨0, _⟩ = b ⟨0, _⟩ + 0; rw [Int.zero_add, Int.add_zero]
    | succ k ih =>
      intro b
      show finSumInt (k + 1) (fun i => b ⟨i.1, _⟩) + b ⟨k + 1, _⟩ =
           b ⟨0, _⟩ + (finSumInt k (fun i => b ⟨i.1 + 1, _⟩) + b ⟨k + 1, _⟩)
      rw [ih (fun i => b ⟨i.1, Nat.lt_succ_of_lt i.2⟩), Int.add_assoc]
  have hrev : ∀ (n : Nat) (a : Fin (n + 1) → Int),
      finSumInt (n + 1) a = finSumInt (n + 1) (fun j => a ⟨n - j.1, by omega⟩) := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro a
      show finSumInt (n + 1) (fun i => a ⟨i.1, _⟩) + a ⟨n + 1, _⟩ =
           finSumInt (n + 2) (fun j => a ⟨n + 1 - j.1, _⟩)
      rw [hhead (n + 1) (fun j => a ⟨n + 1 - j.1, by omega⟩)]
      simp only [Nat.sub_zero]
      rw [Int.add_comm (finSumInt (n + 1) _)]
      apply congrArg (a ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ + ·)
      rw [ih (fun i => a ⟨i.1, Nat.lt_succ_of_lt i.2⟩)]
      apply hcongr; intro i
      have hsub : n + 1 - (i.1 + 1) = n - i.1 := by omega
      simp only [hsub]
  have hswap : ∀ (p : Nat) (F : Nat → Nat → Int),
      finSumInt (p + 1) (fun j => finSumInt (j.1 + 1) (fun i => F i.1 (j.1 - i.1))) =
      finSumInt (p + 1) (fun i => finSumInt (p - i.1 + 1) (fun r => F i.1 r.1)) := by
    intro p; induction p with
    | zero => intro _; rfl
    | succ p ih =>
      intro F
      show finSumInt (p + 1) (fun j => finSumInt (j.1 + 1) (fun i => F i.1 (j.1 - i.1))) +
           finSumInt (p + 2) (fun i => F i.1 (p + 1 - i.1)) =
           finSumInt (p + 1) (fun i => finSumInt (p + 1 - i.1 + 1) (fun r => F i.1 r.1)) +
           finSumInt (p + 1 - (p + 1) + 1) (fun r => F (p + 1) r.1)
      rw [ih F]
      have hstep : finSumInt (p + 2) (fun i => F i.1 (p + 1 - i.1)) =
          finSumInt (p + 1) (fun i => F i.1 (p + 1 - i.1)) + F (p + 1) 0 := by
        show finSumInt (p + 1) (fun i => F i.1 (p + 1 - i.1)) + F (p + 1) (p + 1 - (p + 1)) = _
        rw [Nat.sub_self]
      rw [hstep, ← Int.add_assoc, ← hadd]
      have hlen : ∀ a b (ha : a = b) (g : Nat → Int),
          finSumInt a (fun r => g r.1) = finSumInt b (fun r => g r.1) := by
        intro a b ha g; subst ha; rfl
      have hlast : finSumInt (p + 1 - (p + 1) + 1) (fun r => F (p + 1) r.1) = F (p + 1) 0 := by
        rw [hlen (p + 1 - (p + 1) + 1) 1 (by omega) (fun r => F (p + 1) r)]
        exact Int.zero_add _
      rw [hlast]
      apply congrArg (· + F (p + 1) 0)
      apply hcongr; intro i
      have hsub : p + 1 - i.1 = (p - i.1) + 1 := by omega
      rw [hlen (p + 1 - i.1 + 1) ((p - i.1 + 1) + 1) (by omega) (fun r => F i.1 r)]
      show finSumInt (p - i.1 + 1) (fun r => F i.1 r.1) + F i.1 (p + 1 - i.1) =
           finSumInt (p - i.1 + 1) (fun r => F i.1 r.1) + F i.1 (p - i.1 + 1)
      rw [hsub]
  { Carrier := Fin (N + 1) → Int
    zero := fun _ => 0
    one := fun m => if m.1 = 0 then 1 else 0
    add := fun f g m => f m + g m
    neg := fun f m => -f m
    mul := fun f g m =>
      finSumInt (m.1 + 1) (fun j =>
        f ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_of_lt m.2)⟩ *
        g ⟨m.1 - j.1, Nat.lt_of_le_of_lt (Nat.sub_le m.1 j.1) m.2⟩)
    add_assoc := fun f g k => funext fun m => Int.add_assoc (f m) (g m) (k m)
    zero_add := fun f => funext fun m => Int.zero_add (f m)
    add_left_neg := fun f => funext fun m => Int.add_left_neg (f m)
    add_comm := fun f g => funext fun m => Int.add_comm (f m) (g m)
    mul_assoc := fun f g k => funext fun m => by
      show finSumInt (m.1 + 1) (fun j =>
          finSumInt (j.1 + 1) (fun i =>
            f ⟨i.1, _⟩ * g ⟨j.1 - i.1, _⟩) * k ⟨m.1 - j.1, _⟩) =
        finSumInt (m.1 + 1) (fun i =>
          f ⟨i.1, _⟩ * finSumInt (m.1 - i.1 + 1) (fun r =>
            g ⟨r.1, _⟩ * k ⟨m.1 - i.1 - r.1, _⟩))
      have hL : finSumInt (m.1 + 1) (fun j =>
          finSumInt (j.1 + 1) (fun i =>
            f ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_of_lt (Nat.lt_of_lt_of_le j.2 (Nat.succ_le_of_lt m.2)))⟩ *
            g ⟨j.1 - i.1, Nat.lt_of_le_of_lt (Nat.sub_le j.1 i.1) (Nat.lt_of_lt_of_le j.2 (Nat.succ_le_of_lt m.2))⟩) *
          k ⟨m.1 - j.1, Nat.lt_of_le_of_lt (Nat.sub_le m.1 j.1) m.2⟩) =
        finSumInt (m.1 + 1) (fun j =>
          finSumInt (j.1 + 1) (fun i =>
            (if h1 : i.1 < N + 1 then f ⟨i.1, h1⟩ else 0) *
            (if h2 : j.1 - i.1 < N + 1 then g ⟨j.1 - i.1, h2⟩ else 0) *
            (if h3 : m.1 - (i.1 + (j.1 - i.1)) < N + 1 then k ⟨m.1 - (i.1 + (j.1 - i.1)), h3⟩ else 0))) := by
        apply hcongr; intro j; rw [hmul_r]; apply hcongr; intro i
        have h1 : i.1 < N + 1 := by omega
        have h2 : j.1 - i.1 < N + 1 := by omega
        have h3 : m.1 - j.1 < N + 1 := by omega
        have hij : i.1 + (j.1 - i.1) = j.1 := by omega
        simp only [hij, dif_pos h1, dif_pos h2, dif_pos h3]
      have hR : finSumInt (m.1 + 1) (fun i =>
          f ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_of_lt m.2)⟩ *
          finSumInt (m.1 - i.1 + 1) (fun r =>
            g ⟨r.1, Nat.lt_of_lt_of_le r.2 (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le m.1 i.1) m.2))⟩ *
            k ⟨m.1 - i.1 - r.1, Nat.lt_of_le_of_lt (Nat.sub_le (m.1 - i.1) r.1) (Nat.lt_of_le_of_lt (Nat.sub_le m.1 i.1) m.2)⟩)) =
        finSumInt (m.1 + 1) (fun i =>
          finSumInt (m.1 - i.1 + 1) (fun r =>
            (if h1 : i.1 < N + 1 then f ⟨i.1, h1⟩ else 0) *
            (if h2 : r.1 < N + 1 then g ⟨r.1, h2⟩ else 0) *
            (if h3 : m.1 - (i.1 + r.1) < N + 1 then k ⟨m.1 - (i.1 + r.1), h3⟩ else 0))) := by
        apply hcongr; intro i; rw [hmul_l]; apply hcongr; intro r
        have h1 : i.1 < N + 1 := by omega
        have h2 : r.1 < N + 1 := by omega
        have h3 : m.1 - (i.1 + r.1) < N + 1 := by omega
        have hsub : m.1 - i.1 - r.1 = m.1 - (i.1 + r.1) := by omega
        simp only [hsub, dif_pos h1, dif_pos h2, dif_pos h3, Int.mul_assoc]
      rw [hL, hR]
      exact hswap m.1 (fun a b =>
        (if h1 : a < N + 1 then f ⟨a, h1⟩ else 0) *
        (if h2 : b < N + 1 then g ⟨b, h2⟩ else 0) *
        (if h3 : m.1 - (a + b) < N + 1 then k ⟨m.1 - (a + b), h3⟩ else 0))
    one_mul := fun f => funext fun m => by
      show finSumInt (m.1 + 1) (fun j =>
        (if j.1 = 0 then (1 : Int) else 0) * f ⟨m.1 - j.1, _⟩) = f m
      rw [hsingle (m.1 + 1) 0 (Nat.zero_lt_succ m.1)]
      · simp only [ite_true, Int.one_mul, Nat.sub_zero]
      · intro j hj; simp only [if_neg hj, Int.zero_mul]
    mul_comm := fun f g => funext fun m => by
      show finSumInt (m.1 + 1) (fun j => f ⟨j.1, _⟩ * g ⟨m.1 - j.1, _⟩) =
           finSumInt (m.1 + 1) (fun j => g ⟨j.1, _⟩ * f ⟨m.1 - j.1, _⟩)
      rw [hrev m.1]
      apply hcongr; intro j
      have hsub : m.1 - (m.1 - j.1) = j.1 := by omega
      simp only [hsub, Int.mul_comm]
    left_distrib := fun f g k => funext fun m => by
      show finSumInt (m.1 + 1) (fun j => f ⟨j.1, _⟩ * (g ⟨m.1 - j.1, _⟩ + k ⟨m.1 - j.1, _⟩)) =
           finSumInt (m.1 + 1) (fun j => f ⟨j.1, _⟩ * g ⟨m.1 - j.1, _⟩) +
           finSumInt (m.1 + 1) (fun j => f ⟨j.1, _⟩ * k ⟨m.1 - j.1, _⟩)
      rw [← hadd]
      apply hcongr; intro j; exact Int.mul_add _ _ _ }

def projSpaceChowRing (N : Nat) : TruncGradedRing N :=
  have heval : ∀ (n : Nat) (F : Fin n → (projSpaceChowCRing N).Carrier) (x : Fin (N + 1)),
      finSum (projSpaceChowCRing N) n F x = finSumInt n (fun j => F j x) := by
    intro n; induction n with
    | zero => intro _ _; rfl
    | succ n ih =>
      intro F x
      show finSum (projSpaceChowCRing N) n (fun j => F ⟨j.1, _⟩) x + F ⟨n, _⟩ x =
           finSumInt n (fun j => F ⟨j.1, _⟩ x) + F ⟨n, _⟩ x
      rw [ih]
  have hcongr : ∀ (n : Nat) (a b : Fin n → Int), (∀ i, a i = b i) →
      finSumInt n a = finSumInt n b := by
    intro n; induction n with
    | zero => intro _ _ _; rfl
    | succ n ih =>
      intro a b h
      show finSumInt n (fun i => a ⟨i.1, _⟩) + a ⟨n, _⟩ =
           finSumInt n (fun i => b ⟨i.1, _⟩) + b ⟨n, _⟩
      rw [ih _ _ (fun i => h _), h]
  have hzero : ∀ (n : Nat) (a : Fin n → Int), (∀ i, a i = 0) → finSumInt n a = 0 := by
    intro n; induction n with
    | zero => intro _ _; rfl
    | succ n ih =>
      intro a ha
      show finSumInt n (fun i => a ⟨i.1, _⟩) + a ⟨n, _⟩ = 0
      rw [ih _ (fun i => ha _), ha, Int.zero_add]
  have hsingle : ∀ (n k : Nat) (hk : k < n) (g : Fin n → Int),
      (∀ j : Fin n, j.1 ≠ k → g j = 0) → finSumInt n g = g ⟨k, hk⟩ := by
    intro n; induction n with
    | zero => intro k hk; exact False.elim (Nat.not_lt_zero k hk)
    | succ n ih =>
      intro k hk g hg
      show finSumInt n (fun j => g ⟨j.1, _⟩) + g ⟨n, _⟩ = g ⟨k, hk⟩
      by_cases hkn : k = n
      · subst hkn
        rw [hzero k (fun j => g ⟨j.1, _⟩) (fun j => hg ⟨j.1, _⟩ (Nat.ne_of_lt j.2)), Int.zero_add]
      · have hlt : k < n := by omega
        rw [hg ⟨n, _⟩ (Ne.symm hkn), Int.add_zero]
        exact ih k hlt (fun j => g ⟨j.1, Nat.lt_succ_of_lt j.2⟩) (fun j hj => hg ⟨j.1, _⟩ hj)
  { ring := projSpaceChowCRing N
    proj := fun i f m => if m.1 = i then f m else 0
    ext_proj := fun a b h => funext fun m => by
      have hm := congrFun (h m.1 (Nat.le_of_lt_succ m.2)) m
      simp only [ite_true] at hm
      exact hm
    proj_zero := fun i => funext fun m => by
      show (if m.1 = i then (0 : Int) else 0) = 0; split <;> rfl
    proj_one_zero := funext fun m => by
      show (if m.1 = 0 then (if m.1 = 0 then (1 : Int) else 0) else 0) =
           (if m.1 = 0 then 1 else 0)
      split <;> rfl
    proj_one_pos := fun i hi => funext fun m => by
      show (if m.1 = i then (if m.1 = 0 then (1 : Int) else 0) else 0) = 0
      split
      · next h1 =>
        have hne : m.1 ≠ 0 := by omega
        simp only [if_neg hne]
      · rfl
    proj_add := fun i a b => funext fun m => by
      show (if m.1 = i then a m + b m else 0) =
           (if m.1 = i then a m else 0) + (if m.1 = i then b m else 0)
      split
      · rfl
      · exact (Int.zero_add 0).symm
    proj_neg := fun i a => funext fun m => by
      show (if m.1 = i then -a m else 0) = -(if m.1 = i then a m else 0)
      split <;> rfl
    proj_mul := fun i a b _ => funext fun m => by
      change (if m.1 = i then (projSpaceChowCRing N).mul a b m else 0) =
             finSum (projSpaceChowCRing N) (i + 1)
               (fun j => (projSpaceChowCRing N).mul (fun x => if x.1 = j.1 then a x else 0)
                 (fun x => if x.1 = i - j.1 then b x else 0)) m
      rw [heval]
      by_cases hmi : m.1 = i
      · subst hmi
        simp only [ite_true]
        show finSumInt (m.1 + 1) (fun j => a ⟨j.1, _⟩ * b ⟨m.1 - j.1, _⟩) =
             finSumInt (m.1 + 1) (fun j =>
               finSumInt (m.1 + 1) (fun r =>
                 (if r.1 = j.1 then a ⟨r.1, _⟩ else 0) *
                 (if m.1 - r.1 = m.1 - j.1 then b ⟨m.1 - r.1, _⟩ else 0)))
        apply hcongr; intro j; symm
        rw [hsingle (m.1 + 1) j.1 j.2]
        · simp only [ite_true]
        · intro r hr; simp only [if_neg hr, Int.zero_mul]
      · simp only [if_neg hmi]
        symm
        apply hzero; intro j
        show finSumInt (m.1 + 1) (fun r =>
          (if r.1 = j.1 then a ⟨r.1, _⟩ else 0) *
          (if m.1 - r.1 = i - j.1 then b ⟨m.1 - r.1, _⟩ else 0)) = 0
        apply hzero; intro r
        by_cases hrj : r.1 = j.1
        · have hne : m.1 - r.1 ≠ i - j.1 := by omega
          simp only [if_neg hne, Int.mul_zero]
        · simp only [if_neg hrj, Int.zero_mul]
    proj_proj := fun i j a => funext fun m => by
      change (if m.1 = i then (if m.1 = j then a m else 0) else 0) =
             (if i = j then (fun x => if x.1 = i then a x else 0) else (fun _ => 0)) m
      by_cases hij : i = j
      · subst hij
        simp only [ite_true]
        by_cases hmi : m.1 = i
        · simp only [if_pos hmi]
        · simp only [if_neg hmi]
      · simp only [if_neg hij]
        by_cases hmi : m.1 = i
        · have hmj : m.1 ≠ j := by omega
          simp only [if_pos hmi, if_neg hmj]
        · simp only [if_neg hmi] }

def hyperplaneClass (N : Nat) : (projSpaceChowRing N).ring.Carrier :=
  fun m => if m.1 = 1 then 1 else 0

/-! ## Section 5: Main Theorem -/

/--
**MathOverflow 345818 (Complete Affirmative Resolution)**:
1. **Euler/Veronese locally free inverse**: On any projective coordinate ring `X : ProjCoordRing N`
   ($N \ge 1$) and any twist $d \in \mathbb{N}$, the saturated quotient module `eulerQuotMod X d`
   is globally torsion-free over `X.ring`, its localization on every standard affine chart
   $D_+(x_j)$ ($x_j \neq 0$) is isomorphic to the free module of rank $N$ over `X.ring[x_j⁻¹]`,
   and in any truncated graded ring $(A, h)$ with $h \in A^1$, the total Chern class of its
   2-term resolution `eulerRes N d` is the exact multiplicative inverse of $1 - d h$.
2. **Universal existence of an opposite-sign torsion-free sheaf**: Given any ideal (or module)
   presented as a quotient $\pi : \bigoplus_{j=1}^r R(-d_j) \to I$ with a finite twisted-free
   resolution `ds :: rest` ($r = \mathrm{ds.length}$) whose first $k - 1$ Chern classes vanish
   and whose $k$-th Chern class equals $n \cdot z$ ($1 \le k \le D$), there exists a globally
   torsion-free $R$-module $M$ and a finite twisted-free resolution `resM` for $M$ such that
   `resChern A h resM * resChern A h (ds :: rest) = 1`, `proj i (resChern A h resM) = 0` for all
   $1 \le i < k$, and `proj k (resChern A h resM) = (-n) \cdot z`.
3. **General Chern series inversion**: In any truncated graded ring $A$ of dimension $D$, every
   element $c$ with $c_0 = 1$ has a unique multiplicative inverse $c^{-1}$; if $c_i = 0$ for all
   $1 \le i < k$, then $(c^{-1})_i = 0$ for all $1 \le i < k$ and $(c^{-1})_k = -c_k$.
4. **Concrete $\mathbb{P}^N$ instantiation ($N \ge 2$)**: In $A^*(\mathbb{P}^N) = \mathbb{Z}[h]/(h^{N+1})$,
   the Koszul resolution `[[1, 1], [2]]` of a codimension-2 linear subspace $Z = V(x_0, x_1)$
   satisfies $c_1(\mathcal{I}_Z) = 0$ and $c_2(\mathcal{I}_Z) = +h^2$, whereas the constructed
   torsion-free resolution `directSumRes [[2]] (listDirectSumRes [eulerRes N 1, eulerRes N 1])`
   satisfies $c_1(\mathcal{M}) = 0$ and $c_2(\mathcal{M}) = -h^2$.
-/
theorem main :
    (∀ (N : Nat) (X : ProjCoordRing N) (d : Nat),
      ∃ (htf : IsTorsionFree X.ring (eulerQuotMod X d)),
        (∀ (j : Fin (N + 1)) (hj : X.coord j ≠ X.ring.zero),
          Nonempty (RModIso (locRing X.ring X.isDomain (X.coord j) hj)
            (locMod X.ring X.isDomain (X.coord j) hj (eulerQuotMod X d) htf)
            (freeMod (locRing X.ring X.isDomain (X.coord j) hj) N))) ∧
        (∀ (D : Nat) (A : TruncGradedRing D) (h : A.ring.Carrier),
          IsDegOne A h →
          A.ring.mul (resChern A h (eulerRes N d)) (twistChern A h d) = A.ring.one)) ∧
    (∀ (N D : Nat) (X : ProjCoordRing N) (A : TruncGradedRing D) (h : A.ring.Carrier)
      (I : RMod X.ring) (ds : List Nat) (rest : List (List Nat))
      (pi : RModHom X.ring (freeMod X.ring ds.length) I)
      (k : Nat) (n : Int) (z : A.ring.Carrier),
      IsDegOne A h →
      1 ≤ k → k ≤ D →
      (∀ i, 1 ≤ i → i < k → A.proj i (resChern A h (ds :: rest)) = A.ring.zero) →
      A.proj k (resChern A h (ds :: rest)) = intSmul A.ring n z →
      ∃ (M : RMod X.ring) (resM : List (List Nat)),
        IsTorsionFree X.ring M ∧
        M = directSum X.ring (kerMod X.ring pi) (listDirectSum X.ring (ds.map (eulerQuotMod X))) ∧
        A.ring.mul (resChern A h resM) (resChern A h (ds :: rest)) = A.ring.one ∧
        (∀ i, 1 ≤ i → i < k → A.proj i (resChern A h resM) = A.ring.zero) ∧
        A.proj k (resChern A h resM) = intSmul A.ring (-n) z) ∧
    (∀ (D : Nat) (A : TruncGradedRing D) (c : A.ring.Carrier),
      A.proj 0 c = A.ring.one →
      (A.ring.mul c (chernInv A c) = A.ring.one ∧
       ∀ b, A.ring.mul c b = A.ring.one → b = chernInv A c) ∧
      (∀ k, 1 ≤ k → k ≤ D →
        (∀ i, 1 ≤ i → i < k → A.proj i c = A.ring.zero) →
        (∀ i, 1 ≤ i → i < k → A.proj i (chernInv A c) = A.ring.zero) ∧
        A.proj k (chernInv A c) = A.ring.neg (A.proj k c))) ∧
    (∀ (N : Nat), 2 ≤ N →
      let A := projSpaceChowRing N
      let h := hyperplaneClass N
      let resI : List (List Nat) := [[1, 1], [2]]
      let resM : List (List Nat) :=
        directSumRes [[2]] (listDirectSumRes [eulerRes N 1, eulerRes N 1])
      let h2 := A.ring.mul h h
      A.proj 1 (resChern A h resI) = A.ring.zero ∧
      A.proj 2 (resChern A h resI) = h2 ∧
      A.proj 1 (resChern A h resM) = A.ring.zero ∧
      A.proj 2 (resChern A h resM) = A.ring.neg h2) := by
  sorry

end OMA.S_mo_345818
