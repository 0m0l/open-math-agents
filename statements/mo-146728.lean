import Mathlib.Logic.Equiv.Defs

/-!
# Explicit Semiorthogonal Decomposition of a Skyscraper Sheaf on P^1 (mo-146728)

Under Beilinson's equivalence `D^b(P^1_k) ≃ D^b(Rep_k(K_2))` for the Kronecker quiver
`K_2 : 1 ⇉ 0` (via `RHom(O ⊕ O(1), -)`):
- `O` corresponds to the simple projective representation `P_0 = (0 ⇉ k)`;
- `O(1)` corresponds to the projective representation `P_1 = (k ⇉ k^2)` with arrows
  `alpha(t) = (t, 0)` and `beta(t) = (0, t)`;
- for a closed point `x = [a : b] ∈ P^1(k)` with `(a, b) ≠ (0, 0)`, the skyscraper sheaf
  `k(x)` corresponds to the regular simple representation `R_x = (k ⇉ k)` with arrows
  `alpha(t) = a * t` and `beta(t) = b * t`.

The canonical short exact sequence `0 → O → O(1) → k(x) → 0` corresponds to
`0 → P_0 → P_1 → R_x → 0`, whose rotation gives the unique semiorthogonal decomposition
triangle `B → k(x) → A → B[1]` in `⟨O, O(1)⟩ = D^b(P^1)` with:
- `B = O(1) ∈ ⟨O(1)⟩` (represented by `P_1`),
- `A = O[1] ∈ ⟨O⟩` (represented by `P_0[1] ≃ Cone(P_1 → R_x)`).

Although `Supp(k(x)) = {x}` is a single closed point (detected by `RHom(k(x), k(y)) ≠ 0`),
both semiorthogonal components `B = O(1)` and `A = O[1]` have full support `P^1(k)`.
-/

namespace OMA.S_mo_146728

/-- A minimal self-contained field interface (completely constructive). -/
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

/-- A `k`-vector space over `k : KField`. -/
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

/-- A `k`-linear map between `k`-vector spaces. -/
structure KHom {k : KField} (V W : KVec k) where
  toFun : V.Carrier → W.Carrier
  map_add : ∀ a b, toFun (V.add a b) = W.add (toFun a) (toFun b)
  map_smul : ∀ r a, toFun (V.smul r a) = W.smul r (toFun a)

/-- The 0-dimensional `k`-vector space. -/
abbrev kVecZero (k : KField) : KVec k where
  Carrier := Unit
  zero := ()
  add := fun _ _ => ()
  neg := fun _ => ()
  smul := fun _ _ => ()
  add_assoc := fun _ _ _ => rfl
  add_comm := fun _ _ => rfl
  zero_add := fun _ => rfl
  add_zero := fun _ => rfl
  add_left_neg := fun _ => rfl
  one_smul := fun _ => rfl
  mul_smul := fun _ _ _ => rfl
  smul_add := fun _ _ _ => rfl
  add_smul := fun _ _ _ => rfl

/-- The 1-dimensional `k`-vector space `k`. -/
abbrev kVecOne (k : KField) : KVec k where
  Carrier := k.Carrier
  zero := k.zero
  add := k.add
  neg := k.neg
  smul := k.mul
  add_assoc := k.add_assoc
  add_comm := k.add_comm
  zero_add := k.zero_add
  add_zero := k.add_zero
  add_left_neg := k.add_left_neg
  one_smul := k.one_mul
  mul_smul := k.mul_assoc
  smul_add := k.left_distrib
  add_smul := fun r s a => by
    rw [k.mul_comm (k.add r s) a, k.left_distrib, k.mul_comm a r, k.mul_comm a s]

/-- The 2-dimensional `k`-vector space `k^2`. -/
abbrev kVecTwo (k : KField) : KVec k where
  Carrier := k.Carrier × k.Carrier
  zero := (k.zero, k.zero)
  add := fun a b => (k.add a.1 b.1, k.add a.2 b.2)
  neg := fun a => (k.neg a.1, k.neg a.2)
  smul := fun r a => (k.mul r a.1, k.mul r a.2)
  add_assoc := fun a b c => Prod.ext (k.add_assoc a.1 b.1 c.1) (k.add_assoc a.2 b.2 c.2)
  add_comm := fun a b => Prod.ext (k.add_comm a.1 b.1) (k.add_comm a.2 b.2)
  zero_add := fun a => Prod.ext (k.zero_add a.1) (k.zero_add a.2)
  add_zero := fun a => Prod.ext (k.add_zero a.1) (k.add_zero a.2)
  add_left_neg := fun a => Prod.ext (k.add_left_neg a.1) (k.add_left_neg a.2)
  one_smul := fun a => Prod.ext (k.one_mul a.1) (k.one_mul a.2)
  mul_smul := fun r s a => Prod.ext (k.mul_assoc r s a.1) (k.mul_assoc r s a.2)
  smul_add := fun r a b => Prod.ext (k.left_distrib r a.1 b.1) (k.left_distrib r a.2 b.2)
  add_smul := fun r s a => Prod.ext
    (by rw [k.mul_comm (k.add r s) a.1, k.left_distrib, k.mul_comm a.1 r, k.mul_comm a.1 s])
    (by rw [k.mul_comm (k.add r s) a.2, k.left_distrib, k.mul_comm a.2 r, k.mul_comm a.2 s])

/-- A representation of the Kronecker quiver `K_2 : 1 ⇉ 0` over `k`. -/
structure KronRep (k : KField) where
  V1 : KVec k
  V0 : KVec k
  alpha : KHom V1 V0
  beta : KHom V1 V0

/-- A morphism of Kronecker representations `M → N`. -/
structure KronHom {k : KField} (M N : KronRep k) where
  f1 : KHom M.V1 N.V1
  f0 : KHom M.V0 N.V0
  comm_alpha : ∀ v, f0.toFun (M.alpha.toFun v) = N.alpha.toFun (f1.toFun v)
  comm_beta : ∀ v, f0.toFun (M.beta.toFun v) = N.beta.toFun (f1.toFun v)

/-- Composition of Kronecker morphisms. -/
def kronComp {k : KField} {L M N : KronRep k} (g : KronHom M N) (f : KronHom L M) :
    KronHom L N where
  f1 := {
    toFun := fun v => g.f1.toFun (f.f1.toFun v)
    map_add := fun a b => by rw [f.f1.map_add, g.f1.map_add]
    map_smul := fun r a => by rw [f.f1.map_smul, g.f1.map_smul]
  }
  f0 := {
    toFun := fun v => g.f0.toFun (f.f0.toFun v)
    map_add := fun a b => by rw [f.f0.map_add, g.f0.map_add]
    map_smul := fun r a => by rw [f.f0.map_smul, g.f0.map_smul]
  }
  comm_alpha := fun v => by dsimp only; rw [f.comm_alpha, g.comm_alpha]
  comm_beta := fun v => by dsimp only; rw [f.comm_beta, g.comm_beta]

/-- Identity morphism of a Kronecker representation. -/
def kronId {k : KField} (M : KronRep k) : KronHom M M where
  f1 := { toFun := fun v => v, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
  f0 := { toFun := fun v => v, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
  comm_alpha := fun _ => rfl
  comm_beta := fun _ => rfl

/-- Zero morphism between Kronecker representations. -/
def kronZeroHom {k : KField} (M N : KronRep k) : KronHom M N where
  f1 := {
    toFun := fun _ => N.V1.zero
    map_add := fun _ _ => (N.V1.zero_add N.V1.zero).symm
    map_smul := fun r _ => by
      have h : N.V1.add (N.V1.smul r N.V1.zero) (N.V1.smul r N.V1.zero) =
          N.V1.add (N.V1.smul r N.V1.zero) N.V1.zero := by
        rw [← N.V1.smul_add, N.V1.zero_add, N.V1.add_zero]
      have h1 := congrArg (N.V1.add (N.V1.neg (N.V1.smul r N.V1.zero))) h
      rw [← N.V1.add_assoc, ← N.V1.add_assoc, N.V1.add_left_neg, N.V1.zero_add, N.V1.zero_add] at h1
      exact h1.symm
  }
  f0 := {
    toFun := fun _ => N.V0.zero
    map_add := fun _ _ => (N.V0.zero_add N.V0.zero).symm
    map_smul := fun r _ => by
      have h : N.V0.add (N.V0.smul r N.V0.zero) (N.V0.smul r N.V0.zero) =
          N.V0.add (N.V0.smul r N.V0.zero) N.V0.zero := by
        rw [← N.V0.smul_add, N.V0.zero_add, N.V0.add_zero]
      have h1 := congrArg (N.V0.add (N.V0.neg (N.V0.smul r N.V0.zero))) h
      rw [← N.V0.add_assoc, ← N.V0.add_assoc, N.V0.add_left_neg, N.V0.zero_add, N.V0.zero_add] at h1
      exact h1.symm
  }
  comm_alpha := fun _ => by
    have h : N.V0.add (N.alpha.toFun N.V1.zero) (N.alpha.toFun N.V1.zero) =
        N.V0.add (N.alpha.toFun N.V1.zero) N.V0.zero := by
      rw [← N.alpha.map_add, N.V1.zero_add, N.V0.add_zero]
    have h1 := congrArg (N.V0.add (N.V0.neg (N.alpha.toFun N.V1.zero))) h
    rw [← N.V0.add_assoc, ← N.V0.add_assoc, N.V0.add_left_neg, N.V0.zero_add, N.V0.zero_add] at h1
    exact h1.symm
  comm_beta := fun _ => by
    have h : N.V0.add (N.beta.toFun N.V1.zero) (N.beta.toFun N.V1.zero) =
        N.V0.add (N.beta.toFun N.V1.zero) N.V0.zero := by
      rw [← N.beta.map_add, N.V1.zero_add, N.V0.add_zero]
    have h1 := congrArg (N.V0.add (N.V0.neg (N.beta.toFun N.V1.zero))) h
    rw [← N.V0.add_assoc, ← N.V0.add_assoc, N.V0.add_left_neg, N.V0.zero_add, N.V0.zero_add] at h1
    exact h1.symm

/-- Predicate: `0 → L → M → N → 0` is a short exact sequence in `Rep_k(K_2)`. -/
def IsShortExact {k : KField} {L M N : KronRep k}
    (i : KronHom L M) (q : KronHom M N) : Prop :=
  (∀ x y, i.f1.toFun x = i.f1.toFun y → x = y) ∧
  (∀ x y, i.f0.toFun x = i.f0.toFun y → x = y) ∧
  (∀ z, ∃ y, q.f1.toFun y = z) ∧
  (∀ z, ∃ y, q.f0.toFun y = z) ∧
  (∀ y, q.f1.toFun y = N.V1.zero ↔ ∃ x, i.f1.toFun x = y) ∧
  (∀ y, q.f0.toFun y = N.V0.zero ↔ ∃ x, i.f0.toFun x = y)

/-- A closed `k`-rational point `[a : b] ∈ P^1(k)` represented by homogeneous coordinates. -/
structure P1Point (k : KField) where
  a : k.Carrier
  b : k.Carrier
  nonZero : a ≠ k.zero ∨ b ≠ k.zero

/-- Projective equality `[a : b] = [c : d]` in `P^1(k)` (`a d - b c = 0`). -/
def P1Eq {k : KField} (x y : P1Point k) : Prop :=
  k.mul x.a y.b = k.mul x.b y.a

/-- `P_0 = (0 ⇉ k)`, the Kronecker representation corresponding to `O` on `P^1`. -/
abbrev repO (k : KField) : KronRep k where
  V1 := kVecZero k
  V0 := kVecOne k
  alpha := {
    toFun := fun _ => k.zero
    map_add := fun _ _ => (k.zero_add k.zero).symm
    map_smul := fun r _ => by
      have h : k.add (k.mul r k.zero) (k.mul r k.zero) = k.add (k.mul r k.zero) k.zero := by
        rw [← k.left_distrib, k.zero_add, k.add_zero]
      have h1 := congrArg (k.add (k.neg (k.mul r k.zero))) h
      rw [← k.add_assoc, ← k.add_assoc, k.add_left_neg, k.zero_add, k.zero_add] at h1
      exact h1.symm
  }
  beta := {
    toFun := fun _ => k.zero
    map_add := fun _ _ => (k.zero_add k.zero).symm
    map_smul := fun r _ => by
      have h : k.add (k.mul r k.zero) (k.mul r k.zero) = k.add (k.mul r k.zero) k.zero := by
        rw [← k.left_distrib, k.zero_add, k.add_zero]
      have h1 := congrArg (k.add (k.neg (k.mul r k.zero))) h
      rw [← k.add_assoc, ← k.add_assoc, k.add_left_neg, k.zero_add, k.zero_add] at h1
      exact h1.symm
  }

/-- `P_1 = (k ⇉ k^2)`, the Kronecker representation corresponding to `O(1)` on `P^1`. -/
abbrev repO1 (k : KField) : KronRep k where
  V1 := kVecOne k
  V0 := kVecTwo k
  alpha := {
    toFun := fun t => (t, k.zero)
    map_add := fun _ _ => Prod.ext rfl (k.zero_add k.zero).symm
    map_smul := fun r _ => Prod.ext rfl (by
      have h : k.add (k.mul r k.zero) (k.mul r k.zero) = k.add (k.mul r k.zero) k.zero := by
        rw [← k.left_distrib, k.zero_add, k.add_zero]
      have h1 := congrArg (k.add (k.neg (k.mul r k.zero))) h
      rw [← k.add_assoc, ← k.add_assoc, k.add_left_neg, k.zero_add, k.zero_add] at h1
      exact h1.symm)
  }
  beta := {
    toFun := fun t => (k.zero, t)
    map_add := fun _ _ => Prod.ext (k.zero_add k.zero).symm rfl
    map_smul := fun r _ => Prod.ext (by
      have h : k.add (k.mul r k.zero) (k.mul r k.zero) = k.add (k.mul r k.zero) k.zero := by
        rw [← k.left_distrib, k.zero_add, k.add_zero]
      have h1 := congrArg (k.add (k.neg (k.mul r k.zero))) h
      rw [← k.add_assoc, ← k.add_assoc, k.add_left_neg, k.zero_add, k.zero_add] at h1
      exact h1.symm) rfl
  }

/-- `R_x = (k ⇉ k)` with arrows `a * -` and `b * -`, corresponding to skyscraper sheaf `k(x)`. -/
abbrev repSkyscraper (k : KField) (x : P1Point k) : KronRep k where
  V1 := kVecOne k
  V0 := kVecOne k
  alpha := {
    toFun := fun t => k.mul x.a t
    map_add := fun u v => k.left_distrib x.a u v
    map_smul := fun r u => by dsimp only [kVecOne]; rw [← k.mul_assoc, k.mul_comm x.a r, k.mul_assoc]
  }
  beta := {
    toFun := fun t => k.mul x.b t
    map_add := fun u v => k.left_distrib x.b u v
    map_smul := fun r u => by dsimp only [kVecOne]; rw [← k.mul_assoc, k.mul_comm x.b r, k.mul_assoc]
  }

/-- Canonical inclusion `i_x : P_0 → P_1` (`O → O(1)` vanishing at `x = [a : b]`). -/
def skyIncl (k : KField) (x : P1Point k) : KronHom (repO k) (repO1 k) where
  f1 := {
    toFun := fun _ => k.zero
    map_add := fun _ _ => (k.zero_add k.zero).symm
    map_smul := fun r _ => by
      have h : k.add (k.mul r k.zero) (k.mul r k.zero) = k.add (k.mul r k.zero) k.zero := by
        rw [← k.left_distrib, k.zero_add, k.add_zero]
      have h1 := congrArg (k.add (k.neg (k.mul r k.zero))) h
      rw [← k.add_assoc, ← k.add_assoc, k.add_left_neg, k.zero_add, k.zero_add] at h1
      exact h1.symm
  }
  f0 := {
    toFun := fun t => (k.mul (k.neg x.b) t, k.mul x.a t)
    map_add := fun u v => Prod.ext (k.left_distrib (k.neg x.b) u v) (k.left_distrib x.a u v)
    map_smul := fun r u => Prod.ext
      (by dsimp only [repO, repO1, kVecOne, kVecTwo]; rw [← k.mul_assoc, k.mul_comm (k.neg x.b) r, k.mul_assoc])
      (by dsimp only [repO, repO1, kVecOne, kVecTwo]; rw [← k.mul_assoc, k.mul_comm x.a r, k.mul_assoc])
  }
  comm_alpha := fun _ => Prod.ext
    (by
      have h : k.add (k.mul (k.neg x.b) k.zero) (k.mul (k.neg x.b) k.zero) =
          k.add (k.mul (k.neg x.b) k.zero) k.zero := by
        rw [← k.left_distrib, k.zero_add, k.add_zero]
      have h1 := congrArg (k.add (k.neg (k.mul (k.neg x.b) k.zero))) h
      rw [← k.add_assoc, ← k.add_assoc, k.add_left_neg, k.zero_add, k.zero_add] at h1
      exact h1)
    (by
      have h : k.add (k.mul x.a k.zero) (k.mul x.a k.zero) = k.add (k.mul x.a k.zero) k.zero := by
        rw [← k.left_distrib, k.zero_add, k.add_zero]
      have h1 := congrArg (k.add (k.neg (k.mul x.a k.zero))) h
      rw [← k.add_assoc, ← k.add_assoc, k.add_left_neg, k.zero_add, k.zero_add] at h1
      exact h1)
  comm_beta := fun _ => Prod.ext
    (by
      have h : k.add (k.mul (k.neg x.b) k.zero) (k.mul (k.neg x.b) k.zero) =
          k.add (k.mul (k.neg x.b) k.zero) k.zero := by
        rw [← k.left_distrib, k.zero_add, k.add_zero]
      have h1 := congrArg (k.add (k.neg (k.mul (k.neg x.b) k.zero))) h
      rw [← k.add_assoc, ← k.add_assoc, k.add_left_neg, k.zero_add, k.zero_add] at h1
      exact h1)
    (by
      have h : k.add (k.mul x.a k.zero) (k.mul x.a k.zero) = k.add (k.mul x.a k.zero) k.zero := by
        rw [← k.left_distrib, k.zero_add, k.add_zero]
      have h1 := congrArg (k.add (k.neg (k.mul x.a k.zero))) h
      rw [← k.add_assoc, ← k.add_assoc, k.add_left_neg, k.zero_add, k.zero_add] at h1
      exact h1)

/-- Canonical surjection `q_x : P_1 → R_x` (`O(1) → k(x)`). -/
def skyProj (k : KField) (x : P1Point k) : KronHom (repO1 k) (repSkyscraper k x) where
  f1 := { toFun := fun t => t, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
  f0 := {
    toFun := fun p => k.add (k.mul x.a p.1) (k.mul x.b p.2)
    map_add := fun p q => by
      dsimp only [repO1, repSkyscraper, kVecTwo, kVecOne]
      rw [k.left_distrib x.a p.1 q.1, k.left_distrib x.b p.2 q.2]
      rw [k.add_assoc (k.mul x.a p.1) (k.mul x.a q.1),
        ← k.add_assoc (k.mul x.a q.1) (k.mul x.b p.2),
        k.add_comm (k.mul x.a q.1) (k.mul x.b p.2),
        k.add_assoc (k.mul x.b p.2) (k.mul x.a q.1),
        ← k.add_assoc (k.mul x.a p.1) (k.mul x.b p.2)]
    map_smul := fun r p => by
      dsimp only [repO1, repSkyscraper, kVecTwo, kVecOne]
      rw [k.left_distrib r (k.mul x.a p.1) (k.mul x.b p.2),
        ← k.mul_assoc x.a r p.1, k.mul_comm x.a r, k.mul_assoc r x.a p.1,
        ← k.mul_assoc x.b r p.2, k.mul_comm x.b r, k.mul_assoc r x.b p.2]
  }
  comm_alpha := fun t => by
    dsimp only [repO1, repSkyscraper]
    have h0 : k.mul x.b k.zero = k.zero := by
      have h : k.add (k.mul x.b k.zero) (k.mul x.b k.zero) = k.add (k.mul x.b k.zero) k.zero := by
        rw [← k.left_distrib, k.zero_add, k.add_zero]
      have h1 := congrArg (k.add (k.neg (k.mul x.b k.zero))) h
      rw [← k.add_assoc, ← k.add_assoc, k.add_left_neg, k.zero_add, k.zero_add] at h1
      exact h1
    rw [h0, k.add_zero]
  comm_beta := fun t => by
    dsimp only [repO1, repSkyscraper]
    have h0 : k.mul x.a k.zero = k.zero := by
      have h : k.add (k.mul x.a k.zero) (k.mul x.a k.zero) = k.add (k.mul x.a k.zero) k.zero := by
        rw [← k.left_distrib, k.zero_add, k.add_zero]
      have h1 := congrArg (k.add (k.neg (k.mul x.a k.zero))) h
      rw [← k.add_assoc, ← k.add_assoc, k.add_left_neg, k.zero_add, k.zero_add] at h1
      exact h1
    rw [h0, k.zero_add]

/--
Main Theorem (`mo-146728`):
1. **Beilinson Semiorthogonality of `⟨O, O(1)⟩`**: Over any field `k`,
   - `Hom(O(1), M) ≃ M_1` naturally for all `M ∈ Rep_k(K_2)`, and every short exact sequence
     `0 → L → E → O(1) → 0` splits (`O(1)` is projective, so `Ext^n(O(1), O) = 0` for all `n >= 1`);
   - `Hom(O(1), O) = 0` (every morphism `P_1 → P_0` is zero), while `Hom(O, O(1)) ≃ k^2`
     (semiorthogonality is strictly one-sided).
2. **Explicit Semiorthogonal Decomposition of `k(x)`**: For every closed point `x = [a : b] ∈ P^1(k)`,
   `0 → O → O(1) → k(x) → 0` (`skyIncl`, `skyProj`) is a short exact sequence in `Rep_k(K_2)`,
   so rotating gives the canonical semiorthogonal decomposition triangle
   `O(1) → k(x) → O[1] → O(1)[1]` with `B = O(1) ∈ ⟨O(1)⟩` and `A = O[1] ∈ ⟨O⟩`
   (concretely `P_0[1] → Cone(q_x)` is a quasi-isomorphism). Moreover, the projection
   `q_x^* : Hom(O(1), O(1)) → Hom(O(1), k(x))` is a bijection, reflecting uniqueness of the
   `⟨O(1)⟩`-component.
3. **Exact Support Expansion (`Supp(k(x)) = {x} ⊊ P^1 = Supp(A) = Supp(B)`)**:
   For every `x, y ∈ P^1(k)`:
   - `Hom(O(1), k(y)) ≃ k` and `Hom(O, k(y)) ≃ k` are non-zero at EVERY `y ∈ P^1(k)`
     (full support `P^1(k)` for both `B = O(1)` and `A = O[1]`);
   - `(∃ f : Hom(k(x), k(y)), f ≠ 0) ↔ P1Eq x y`;
   - for the induced map `i_x^* : Hom(O(1), k(y)) → Hom(O, k(y))` computing `Ext^1(k(x), k(y))`
     as `coker(i_x^*)`: `i_x^*` is surjective iff `¬ P1Eq x y` (so `Ext^1(k(x), k(y)) = 0`
     whenever `y ≠ x`, and `Ext^1(k(x), k(x)) ≠ 0`).
4. **Non-Degenerate Positive and Negative Witnesses over `F_3`**:
   There exist a concrete field `k` (`F_3`) and distinct points `x, y ∈ P^1(k)` such that
   `¬ P1Eq x y`, `y ∉ Supp(k(x))` (`Hom(k(x), k(y)) = 0` and `i_x^*` is bijective), yet
   both `B = O(1)` and `A = O[1]` have non-zero Hom to `k(y)`, and `Hom(O, O(1))` contains
   two distinct non-zero morphisms (showing reversed order `⟨O(1), O⟩` fails semiorthogonality).
-/
theorem main :
    -- Part 1: Semiorthogonality of ⟨O, O(1)⟩
    (∀ (k : KField),
      (∀ (M : KronRep k), Nonempty (Equiv (KronHom (repO1 k) M) M.V1.Carrier)) ∧
      (∀ (L E : KronRep k) (i : KronHom L E) (q : KronHom E (repO1 k)),
        IsShortExact i q → ∃ s : KronHom (repO1 k) E, kronComp q s = kronId (repO1 k)) ∧
      (∀ f : KronHom (repO1 k) (repO k), f = kronZeroHom (repO1 k) (repO k)) ∧
      Nonempty (Equiv (KronHom (repO k) (repO1 k)) (k.Carrier × k.Carrier))) ∧
    -- Part 2: Explicit semiorthogonal decomposition triangle B = O(1), A = O[1] for k(x)
    (∀ (k : KField) (x : P1Point k),
      IsShortExact (skyIncl k x) (skyProj k x) ∧
      Function.Bijective (fun g : KronHom (repO1 k) (repO1 k) => kronComp (skyProj k x) g)) ∧
    -- Part 3: Support dichotomy — full support for B = O(1) and A = O[1], point support {x} for k(x)
    (∀ (k : KField) (x y : P1Point k),
      (∃ f : KronHom (repO1 k) (repSkyscraper k y), f ≠ kronZeroHom (repO1 k) (repSkyscraper k y)) ∧
      (∃ f : KronHom (repO k) (repSkyscraper k y), f ≠ kronZeroHom (repO k) (repSkyscraper k y)) ∧
      ((∃ f : KronHom (repSkyscraper k x) (repSkyscraper k y),
          f ≠ kronZeroHom (repSkyscraper k x) (repSkyscraper k y)) ↔ P1Eq x y) ∧
      ((∀ g : KronHom (repO k) (repSkyscraper k y),
          ∃ f : KronHom (repO1 k) (repSkyscraper k y),
            kronComp f (skyIncl k x) = g) ↔ ¬ P1Eq x y)) ∧
    -- Part 4: Concrete positive and negative witnesses over F_3
    (∃ (k : KField) (x y : P1Point k),
      ¬ P1Eq x y ∧
      (∀ f : KronHom (repSkyscraper k x) (repSkyscraper k y),
        f = kronZeroHom (repSkyscraper k x) (repSkyscraper k y)) ∧
      Function.Bijective (fun f : KronHom (repO1 k) (repSkyscraper k y) =>
        kronComp f (skyIncl k x)) ∧
      (∃ fB : KronHom (repO1 k) (repSkyscraper k y),
        fB ≠ kronZeroHom (repO1 k) (repSkyscraper k y)) ∧
      (∃ fA : KronHom (repO k) (repSkyscraper k y),
        fA ≠ kronZeroHom (repO k) (repSkyscraper k y)) ∧
      (∃ h1 h2 : KronHom (repO k) (repO1 k),
        h1 ≠ kronZeroHom (repO k) (repO1 k) ∧
        h2 ≠ kronZeroHom (repO k) (repO1 k) ∧
        h1 ≠ h2)) := by
  sorry

end OMA.S_mo_146728
