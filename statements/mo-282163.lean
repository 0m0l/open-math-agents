import Mathlib.Init

/-!
# MathOverflow 282163: Étale cohomology of tori over `A((t))`

Reference: https://mathoverflow.net/questions/282163

Question:
Let `k` be an algebraically closed field, `A` a strictly henselian local `k`-algebra, and `T` a
torus over `k((t))`. Can we compute `H^1(A((t)), T)`?

Mathematical Answer:
Yes. Assume `T` splits over a tamely ramified finite cyclic Kummer extension
`L = k((t^(1/n))) / k((t))` with Galois group `C_n = <sigma>` (for `char(k) = 0`, every finite
extension of `k((t))` has this form). Set `u = t^(1/n)` and consider the `C_n`-Galois cover
`A((u)) / A((t))`. By the Hochschild-Serre (Cartan-Leray) spectral sequence and Hilbert's
Theorem 90 on the split cover `T_{A((u))} ~ G_m^r`, there is a 4-term exact sequence
  `0 -> H^1(C_n, T(A((u)))) -> H^1_et(A((t)), T) -> (X_*(T) ⊗_Z Pic(A((u))))^{C_n} -> H^2(C_n, T(A((u))))`.

For a strictly henselian local `k`-algebra domain `A` (`k = k-bar`, `char(k)` not dividing `n`),
the unit group `A((u))^x` decomposes as `Z * u (+) A^x (+) (1 + u A[[u]])`, where:
- `sigma(u) = zeta_n * u` for a primitive `n`-th root of unity `zeta_n in A^x`,
- `A^x` is `n`-divisible with `n`-torsion `A^x[n] = <zeta_n> ~ Z / n Z` (Hensel's lemma),
- the principal units `P = 1 + u A[[u]]` are uniquely `n`-divisible, hence `C_n`-acyclic.

From these structural properties alone (without assuming any cohomological vanishing), we prove:
1. (Acyclicity of uniquely `n`-divisible `C_n`-modules) For every `n >= 1` and every uniquely
   `n`-divisible `C_n`-module `P`, both `H^1(C_n, P) = 0` and `H^2(C_n, P) = 0`.
2. (Hilbert 90 & Norm Surjectivity for `A((t^(1/n))) / A((t))`) For every `n >= 1` and every
   `KummerLaurentUnits n`, both `H^1(C_n, A((u))^x) = 0` and `H^2(C_n, A((u))^x) = 0`.
3. (Split and Anisotropic Tori) Both `H^1(C_n, T(A((u)))) = 0` and `H^2(C_n, T(A((u)))) = 0` hold
   for every split torus `G_m^r` (all `n >= 1`) and for the rank-1 anisotropic norm-1 torus
   `T = R^(1)_{k((t^(1/2)))/k((t))} G_m` (where the sign twist swaps `H^1` and `H^2` of `C_2`).
4. (Computation of `H^1_et(A((t)), T)`) Whenever the outer Galois cohomology groups vanish in the
   Hochschild-Serre exact sequence, restriction gives a canonical group isomorphism
     `H^1_et(A((t)), T) ~ (X_*(T) ⊗_Z Pic(A((t^(1/n)))))^{C_n}`.
   In particular:
   - If `Pic(A((t^(1/n)))) = 0` (e.g. `A` regular / UFD, or `A = k`), then `H^1_et(A((t)), T) = 0`.
   - If `Pic(A((t^(1/n)))) != 0` (non-UFD strictly henselian local `A`), `H^1_et(A((t)), T)` can
     be nontrivial: for `G_m` it equals `Pic(A((t)))`, while for `R^(1) G_m` it equals the
     anti-invariant subgroup `Pic(A((t^(1/2))))^-`, which vanishes if `sigma^*` acts trivially on
     a 2-torsion-free Picard group and is nontrivial if `sigma^*` acts by inversion.
5. (Unconditional Non-Vacuity) For every `n >= 1`, there exists a concrete `KummerLaurentUnits n`
   (built from `Z x (Q/Z) x Q` from first principles), and for `n = 2` one with nontrivial
   Galois action on principal units `P`.
-/

namespace OMA.S_mo_282163

/-! ## Section 1: Abelian Groups, Homomorphisms, and Cyclic Galois Modules -/

/-- An abelian group written additively, defined from first principles. -/
structure AbGrp : Type 1 where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c : Carrier, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : Carrier, add a b = add b a
  zero_add : ∀ a : Carrier, add zero a = a
  neg_add : ∀ a : Carrier, add (neg a) a = zero

/-- Natural number scalar multiplication `k • x` in an abelian group. -/
def AbGrp.nsmul (A : AbGrp) : Nat → A.Carrier → A.Carrier
  | 0, _ => A.zero
  | k + 1, x => A.add x (A.nsmul k x)

/-- Signed integer scalar multiplication `z • x` in an abelian group. -/
def AbGrp.zsmul (A : AbGrp) : Int → A.Carrier → A.Carrier
  | Int.ofNat k, x => A.nsmul k x
  | Int.negSucc k, x => A.neg (A.nsmul (k + 1) x)

/-- Group homomorphism between abelian groups. -/
structure AbHom (A B : AbGrp) : Type where
  toFun : A.Carrier → B.Carrier
  map_add : ∀ x y : A.Carrier, toFun (A.add x y) = B.add (toFun x) (toFun y)

/-- Predicate that a group homomorphism is bijective (hence an isomorphism of abelian groups). -/
def AbHom.IsIso {A B : AbGrp} (f : AbHom A B) : Prop :=
  (∀ x y : A.Carrier, f.toFun x = f.toFun y → x = y) ∧
  (∀ b : B.Carrier, ∃ a : A.Carrier, f.toFun a = b)

/-- Predicate that an abelian group is trivial (every element equals `0`). -/
def AbGrp.IsTrivial (A : AbGrp) : Prop :=
  ∀ x : A.Carrier, x = A.zero

/-- Predicate that an abelian group is `n`-divisible. -/
def AbGrp.IsDivisible (A : AbGrp) (n : Nat) : Prop :=
  ∀ x : A.Carrier, ∃ y : A.Carrier, A.nsmul n y = x

/-- Predicate that an abelian group is `n`-torsion-free. -/
def AbGrp.IsTorsionFree (A : AbGrp) (n : Nat) : Prop :=
  ∀ x : A.Carrier, A.nsmul n x = A.zero → x = A.zero

/-- Iterate a function `k` times. -/
def iterFun {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => f (iterFun f k x)

/-- A `C_n`-module: an abelian group equipped with an automorphism `act` (`sigma`) satisfying
`sigma^n = id`. -/
structure CyclicModule (n : Nat) : Type 1 where
  ab : AbGrp
  act : ab.Carrier → ab.Carrier
  act_add : ∀ x y : ab.Carrier, act (ab.add x y) = ab.add (act x) (act y)
  act_pow_n : ∀ x : ab.Carrier, iterFun act n x = x

/-- The norm operator `N_M(x) = sum_{j=0}^{n-1} sigma^j(x)` on a `C_n`-module. -/
def CyclicModule.normSum {n : Nat} (M : CyclicModule n) : Nat → M.ab.Carrier → M.ab.Carrier
  | 0, _ => M.ab.zero
  | k + 1, x => M.ab.add (iterFun M.act k x) (M.normSum k x)

/-- Full norm `N_M(x) = sum_{j=0}^{n-1} sigma^j(x)`. -/
def CyclicModule.norm {n : Nat} (M : CyclicModule n) (x : M.ab.Carrier) : M.ab.Carrier :=
  M.normSum n x

/-- Augmentation operator `(sigma - 1)(x) = sigma(x) - x`. -/
def CyclicModule.aug {n : Nat} (M : CyclicModule n) (x : M.ab.Carrier) : M.ab.Carrier :=
  M.ab.add (M.act x) (M.ab.neg x)

/-- Vanishing of the first cyclic cohomology group `H^1(C_n, M) = ker(N_M) / im(sigma - 1)`. -/
def CyclicModule.H1Zero {n : Nat} (M : CyclicModule n) : Prop :=
  ∀ x : M.ab.Carrier, M.norm x = M.ab.zero → ∃ y : M.ab.Carrier, M.aug y = x

/-- Vanishing of the second cyclic cohomology group `H^2(C_n, M) = M^{C_n} / im(N_M)`. -/
def CyclicModule.H2Zero {n : Nat} (M : CyclicModule n) : Prop :=
  ∀ x : M.ab.Carrier, M.act x = x → ∃ y : M.ab.Carrier, M.norm y = x

/-- Product `C_n`-module `M^r` (modeling `T(A((u)))` for a split torus `T = G_m^r` of rank `r`). -/
def splitTorusModule {n : Nat} (M : CyclicModule n) (r : Nat) : CyclicModule n where
  ab :=
    { Carrier := Fin r → M.ab.Carrier
      zero := fun _ => M.ab.zero
      add := fun f g i => M.ab.add (f i) (g i)
      neg := fun f i => M.ab.neg (f i)
      add_assoc := fun f g h => funext fun i => M.ab.add_assoc (f i) (g i) (h i)
      add_comm := fun f g => funext fun i => M.ab.add_comm (f i) (g i)
      zero_add := fun f => funext fun i => M.ab.zero_add (f i)
      neg_add := fun f => funext fun i => M.ab.neg_add (f i) }
  act := fun f i => M.act (f i)
  act_add := fun f g => funext fun i => M.act_add (f i) (g i)
  act_pow_n := fun f => funext fun i => by
    have hiter : ∀ k : Nat, iterFun (fun (h : Fin r → M.ab.Carrier) (j : Fin r) => M.act (h j)) k f i =
        iterFun M.act k (f i) := by
      intro k
      induction k with
      | zero => rfl
      | succ m ih => exact congrArg M.act ih
    rw [hiter n, M.act_pow_n (f i)]

/-- Sign-twisted `C_2`-module `M^-` with Galois action `sigma_T(x) = -sigma(x)` (modeling
`T(A((t^(1/2))))` for the rank-1 anisotropic norm-1 torus `T = R^(1)_{k((t^(1/2)))/k((t))} G_m`). -/
def signTwistModule (M : CyclicModule 2) : CyclicModule 2 where
  ab := M.ab
  act := fun x => M.ab.neg (M.act x)
  act_add := fun x y => by
    rw [M.act_add]
    have hneg : ∀ a b : M.ab.Carrier, M.ab.neg (M.ab.add a b) = M.ab.add (M.ab.neg a) (M.ab.neg b) := by
      intro a b
      have h1 : M.ab.add (M.ab.add (M.ab.neg a) (M.ab.neg b)) (M.ab.add a b) = M.ab.zero := by
        rw [M.ab.add_assoc, ← M.ab.add_assoc (M.ab.neg b), M.ab.add_comm (M.ab.neg b) a,
            M.ab.add_assoc a, M.ab.neg_add, M.ab.add_comm a M.ab.zero, M.ab.zero_add,
            M.ab.neg_add]
      have h2 := congrArg (fun t => M.ab.add t (M.ab.neg (M.ab.add a b))) h1
      rw [M.ab.zero_add, M.ab.add_assoc, M.ab.add_comm (M.ab.add a b), M.ab.neg_add,
          M.ab.add_comm _ M.ab.zero, M.ab.zero_add] at h2
      exact h2.symm
    exact hneg (M.act x) (M.act y)
  act_pow_n := fun x => by
    show M.ab.neg (M.act (M.ab.neg (M.act x))) = x
    have hact_zero : M.act M.ab.zero = M.ab.zero := by
      have h1 := M.act_add M.ab.zero M.ab.zero
      rw [M.ab.zero_add] at h1
      have h2 := congrArg (fun t => M.ab.add (M.ab.neg (M.act M.ab.zero)) t) h1
      rw [M.ab.neg_add, ← M.ab.add_assoc, M.ab.neg_add, M.ab.zero_add] at h2
      exact h2.symm
    have hact_neg : ∀ a : M.ab.Carrier, M.act (M.ab.neg a) = M.ab.neg (M.act a) := by
      intro a
      have h1 : M.ab.add (M.act (M.ab.neg a)) (M.act a) = M.ab.zero := by
        rw [← M.act_add, M.ab.neg_add, hact_zero]
      have h2 := congrArg (fun t => M.ab.add t (M.ab.neg (M.act a))) h1
      rw [M.ab.zero_add, M.ab.add_assoc, M.ab.add_comm (M.act a), M.ab.neg_add,
          M.ab.add_comm _ M.ab.zero, M.ab.zero_add] at h2
      exact h2
    have hneg_neg : ∀ a : M.ab.Carrier, M.ab.neg (M.ab.neg a) = a := by
      intro a
      have h1 := M.ab.neg_add a
      have h2 := congrArg (fun t => M.ab.add (M.ab.neg (M.ab.neg a)) t) h1
      rw [M.ab.add_comm _ M.ab.zero, M.ab.zero_add, ← M.ab.add_assoc, M.ab.neg_add,
          M.ab.zero_add] at h2
      exact h2.symm
    rw [hact_neg, hneg_neg]
    exact M.act_pow_n x

/-! ## Section 2: Kummer-Laurent Unit Group `A((t^(1/n)))^x` over Strictly Henselian Local `A` -/

/-- Structural model of the multiplicative group `M = A((u))^x` (`u = t^(1/n)`) of a tamely
ramified cyclic Kummer-Laurent extension `A((u)) / A((t))` over a strictly henselian local
`k`-algebra domain `A` (`k = k-bar`, `char(k)` not dividing `n`).

No cohomological vanishing is assumed: only the decomposition `A((u))^x ~ Z * u (+) A^x (+) P`,
`sigma(u) = zeta_n * u`, `n`-divisibility and cyclic `n`-torsion `A^x[n] = <zeta_n>` of `A^x`
(from Hensel's lemma and `k = k-bar`), and unique `n`-divisibility of the principal units
`P = 1 + u A[[u]]`. -/
structure KummerLaurentUnits (n : Nat) : Type 1 where
  M : CyclicModule n
  AUnits : AbGrp
  P : CyclicModule n
  inclA : AbHom AUnits M.ab
  inclP : AbHom P.ab M.ab
  inclA_act : ∀ a : AUnits.Carrier, M.act (inclA.toFun a) = inclA.toFun a
  inclP_act : ∀ p : P.ab.Carrier, M.act (inclP.toFun p) = inclP.toFun (P.act p)
  u : M.ab.Carrier
  zeta : AUnits.Carrier
  zeta_order : ∀ k : Int, AUnits.zsmul k zeta = AUnits.zero ↔ ∃ q : Int, k = (n : Int) * q
  act_u : M.act u = M.ab.add u (inclA.toFun zeta)
  AUnits_div : AUnits.IsDivisible n
  AUnits_ntors : ∀ a : AUnits.Carrier, AUnits.nsmul n a = AUnits.zero →
    ∃ r : Int, a = AUnits.zsmul r zeta
  P_div : P.ab.IsDivisible n
  P_tf : P.ab.IsTorsionFree n
  decomp : ∀ x : M.ab.Carrier, ∃ (m : Int) (a : AUnits.Carrier) (p : P.ab.Carrier),
    x = M.ab.add (M.ab.zsmul m u) (M.ab.add (inclA.toFun a) (inclP.toFun p))
  decomp_unique : ∀ (m1 m2 : Int) (a1 a2 : AUnits.Carrier) (p1 p2 : P.ab.Carrier),
    M.ab.add (M.ab.zsmul m1 u) (M.ab.add (inclA.toFun a1) (inclP.toFun p1)) =
    M.ab.add (M.ab.zsmul m2 u) (M.ab.add (inclA.toFun a2) (inclP.toFun p2)) →
    m1 = m2 ∧ a1 = a2 ∧ p1 = p2

/-! ## Section 3: Hochschild-Serre Exact Sequence & Picard Invariants -/

/-- A 4-term exact sequence `0 -> H1Gal -> H1Et -> PicInv -> H2Gal` of abelian groups, modeling
the low-degree Hochschild-Serre (Cartan-Leray) exact sequence for the `C_n`-Galois cover
`A((t^(1/n))) / A((t))`. -/
structure HSExactSeq (H1Gal H1Et PicInv H2Gal : AbGrp) : Type where
  inf : AbHom H1Gal H1Et
  res : AbHom H1Et PicInv
  d2 : AbHom PicInv H2Gal
  inf_inj : ∀ x y : H1Gal.Carrier, inf.toFun x = inf.toFun y → x = y
  exact_at_H1Et : ∀ x : H1Et.Carrier, res.toFun x = PicInv.zero ↔ ∃ a : H1Gal.Carrier, inf.toFun a = x
  exact_at_PicInv : ∀ y : PicInv.Carrier, d2.toFun y = H2Gal.zero ↔ ∃ x : H1Et.Carrier, res.toFun x = y

/-- The `C_n`-invariant subgroup `M^{C_n}` of a `C_n`-module `M` (modeling
`(X_*(T) ⊗_Z Pic(A((t^(1/n)))))^{C_n}`). -/
def fixedSubgroup {n : Nat} (M : CyclicModule n) : AbGrp where
  Carrier := { x : M.ab.Carrier // M.act x = x }
  zero := ⟨M.ab.zero, by
    have h1 := M.act_add M.ab.zero M.ab.zero
    rw [M.ab.zero_add] at h1
    have h2 := congrArg (fun t => M.ab.add (M.ab.neg (M.act M.ab.zero)) t) h1
    rw [M.ab.neg_add, ← M.ab.add_assoc, M.ab.neg_add, M.ab.zero_add] at h2
    exact h2.symm⟩
  add := fun x y => ⟨M.ab.add x.1 y.1, by rw [M.act_add, x.2, y.2]⟩
  neg := fun x => ⟨M.ab.neg x.1, by
    have hzero : M.act M.ab.zero = M.ab.zero := by
      have h1 := M.act_add M.ab.zero M.ab.zero
      rw [M.ab.zero_add] at h1
      have h2 := congrArg (fun t => M.ab.add (M.ab.neg (M.act M.ab.zero)) t) h1
      rw [M.ab.neg_add, ← M.ab.add_assoc, M.ab.neg_add, M.ab.zero_add] at h2
      exact h2.symm
    have h1 : M.ab.add (M.act (M.ab.neg x.1)) (M.act x.1) = M.ab.zero := by
      rw [← M.act_add, M.ab.neg_add, hzero]
    rw [x.2] at h1
    have h2 := congrArg (fun t => M.ab.add t (M.ab.neg x.1)) h1
    rw [M.ab.zero_add, M.ab.add_assoc, M.ab.add_comm x.1, M.ab.neg_add,
        M.ab.add_comm _ M.ab.zero, M.ab.zero_add] at h2
    exact h2⟩
  add_assoc := fun a b c => Subtype.ext (M.ab.add_assoc a.1 b.1 c.1)
  add_comm := fun a b => Subtype.ext (M.ab.add_comm a.1 b.1)
  zero_add := fun a => Subtype.ext (M.ab.zero_add a.1)
  neg_add := fun a => Subtype.ext (M.ab.neg_add a.1)

/-- The additive group `Z` as an `AbGrp`. -/
def intAbGrp : AbGrp where
  Carrier := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  neg_add := Int.add_left_neg

/-- Trivial `C_2`-module structure on `Z` (modeling a Picard group `Z` with trivial `sigma^*`). -/
def intTrivialC2 : CyclicModule 2 where
  ab := intAbGrp
  act := id
  act_add := fun _ _ => rfl
  act_pow_n := fun _ => rfl

/-- Sign-action `C_2`-module structure on `Z` (modeling a Picard group `Z` with `sigma^* = -id`). -/
def intSignC2 : CyclicModule 2 where
  ab := intAbGrp
  act := Int.neg
  act_add := fun _ _ => Int.neg_add
  act_pow_n := fun x => Int.neg_neg x

/-! ## Main Theorem -/

/-- Complete resolution of MathOverflow 282163:
1. (Cyclic cohomology basics & acyclicity) For every `n >= 1` and every `CyclicModule n` `M`,
   `im(sigma - 1) <= ker(N_M)` and `im(N_M) <= M^{C_n}`; moreover, if `M` is uniquely
   `n`-divisible, then `H^1(C_n, M) = 0` and `H^2(C_n, M) = 0`.
2. (Hilbert 90 & Norm Surjectivity on `A((t^(1/n)))^x`) For every `n >= 1` and every
   `K : KummerLaurentUnits n`, both `H^1(C_n, K.M) = 0` and `H^2(C_n, K.M) = 0`.
3. (Split and Anisotropic Tori over `A((t))`)
   - For every `n >= 1`, `r : Nat`, and `K : KummerLaurentUnits n`, the split rank-`r` torus
     `G_m^r` satisfies `H^1(C_n, G_m^r(A((u)))) = 0` and `H^2(C_n, G_m^r(A((u)))) = 0`.
   - For every `K : KummerLaurentUnits 2`, the rank-1 anisotropic norm-1 torus
     `T = R^(1)_{k((t^(1/2)))/k((t))} G_m` satisfies `H^1(C_2, T(A((u)))) = 0` and
     `H^2(C_2, T(A((u)))) = 0`.
4. (Hochschild-Serre Reduction & Vanishing/Non-Vanishing Dichotomy for `H^1_et(A((t)), T)`)
   - In any `HSExactSeq H1Gal H1Et PicInv H2Gal`, if `H1Gal` and `H2Gal` are trivial, then
     `res : H1Et -> PicInv` is a group isomorphism (`H1Et ~ (X_*(T) ⊗_Z Pic(A((t^(1/n)))))^{C_n}`).
   - In particular, when `PicInv` is also trivial (e.g. `A` regular / UFD, or `A = k`),
     `H1Et` is trivial (`H^1_et(A((t)), T) = 0`).
   - When `Pic(A((t^(1/2)))) = Z` is nontrivial (non-UFD strictly henselian local `A`):
     * For `G_m` with trivial `sigma^*`, `(Pic)^{C_2} = Z` is nontrivial (`exists x != 0`);
     * For `R^(1) G_m` with trivial `sigma^*` on `Pic = Z`, the twisted invariants
       `(Z^-)^{C_2}` are trivial (vanishing despite nontrivial `Pic`!);
     * For `R^(1) G_m` with inversion `sigma^* = -id` on `Pic = Z`, the twisted invariants
       `((Z^-)^-)^{C_2} = Z` are nontrivial (`exists x != 0`).
5. (Unconditional Non-Vacuity) For every `n >= 1`, there exists a concrete
   `KummerLaurentUnits n`, and for `n = 2` there exists a `K : KummerLaurentUnits 2` whose
   principal unit group `K.P` has nontrivial `C_2`-action (`exists p, K.P.act p != p`). -/
theorem main :
    (∀ (n : Nat) (M : CyclicModule n),
      (∀ x : M.ab.Carrier, M.norm (M.aug x) = M.ab.zero) ∧
      (∀ x : M.ab.Carrier, M.act (M.norm x) = M.norm x) ∧
      (1 ≤ n → M.ab.IsDivisible n → M.ab.IsTorsionFree n → M.H1Zero ∧ M.H2Zero)) ∧
    (∀ (n : Nat), 1 ≤ n → ∀ K : KummerLaurentUnits n, K.M.H1Zero ∧ K.M.H2Zero) ∧
    (∀ (n r : Nat), 1 ≤ n → ∀ K : KummerLaurentUnits n,
      (splitTorusModule K.M r).H1Zero ∧ (splitTorusModule K.M r).H2Zero) ∧
    (∀ K : KummerLaurentUnits 2,
      (signTwistModule K.M).H1Zero ∧ (signTwistModule K.M).H2Zero) ∧
    (∀ {H1Gal H1Et PicInv H2Gal : AbGrp} (S : HSExactSeq H1Gal H1Et PicInv H2Gal),
      H1Gal.IsTrivial → H2Gal.IsTrivial →
      S.res.IsIso ∧ (PicInv.IsTrivial → H1Et.IsTrivial)) ∧
    (∃ x : (fixedSubgroup intTrivialC2).Carrier, x ≠ (fixedSubgroup intTrivialC2).zero) ∧
    (fixedSubgroup (signTwistModule intTrivialC2)).IsTrivial ∧
    (∃ x : (fixedSubgroup (signTwistModule intSignC2)).Carrier,
      x ≠ (fixedSubgroup (signTwistModule intSignC2)).zero) ∧
    (∀ n : Nat, 1 ≤ n → Nonempty (KummerLaurentUnits n)) ∧
    (∃ K : KummerLaurentUnits 2, ∃ p : K.P.ab.Carrier, K.P.act p ≠ p) := by
  sorry

end OMA.S_mo_282163
