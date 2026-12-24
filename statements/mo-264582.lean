import Mathlib.Init

/-!
# MathOverflow 264582: Differences between KKO and KKR in Kasparov theory

Reference: MathOverflow 264582 ("Différences between KKO and KKR in Kasparov theory").

In Kasparov's operator K-theory, the category `ralg` of real C*-algebras is equivalent to
the category `Ralg_r` of complex C*-algebras equipped with an antilinear involution `τ`
(`τ(ab) = τ(a)τ(b)`, `τ(λa) = λ̄ τ(a)`), and the bifunctors `KKO` and `KKR` commute with
this equivalence. Yet Kasparov defines Bott elements `α_{p,q}` in
`KR_{p-q}(ℝ^{p,q}) = KKR(C₀(ℝ^{p,q}) ⊗ Cl_{p,q}, ℂ)` and only `α_n` in
`KO_n(ℝ^n) = KKO(C₀(ℝ^n) ⊗ Cl_{n,0}, ℝ)`.

We formalize the complete algebraic and geometric resolution:
1. **Exact Equivalence `ralg ≃ Ralg_r`**: Over any commutative ring `K` with `2` invertible
   (`CommRing2`), the functors `Complexify : RealAlg K ⇄ RealStarAlg K : FixedReal` form
   a strict equivalence of categories with explicit natural algebra isomorphisms
   `FixedReal (Complexify A) ≅ A` and `Complexify (FixedReal B) ≅ B`.
2. **Clifford Algebras `Cl_{p,q}` & `(1,1)` Matrix Split**: Under complexification, setting
   `f_k = i · ε_k` transforms the `q` negative-square Clifford generators into positive-square
   generators with `τ(e_j) = +e_j` and `τ(f_k) = -f_k`; moreover `M₂(K)` explicitly realizes
   the Clifford algebra `Cl_{1,1}(K)`.
3. **KKO–KKR Compatibility & `(1,1)`/`(8,0)` Bott Reduction**:
   - There is **no** obstruction to defining `α_{p,q}` in `KKO`: any compatible bifunctors
     `(KKO, KKR)` satisfy `KKR B (Complexify K) ≅ KKO (FixedReal B) K` for every Real
     algebra `B` (including `C₀(ℝ^{p,q}) ⊗ Cl_{p,q}`).
   - Under `(1,1)`- and `(8,0)`-periodicity, every signature `(p, q)` reduces uniquely to a
     pure `(n, 0)` signature with `n = (p + 7 * q) % 8 < 8`, so `α_{p,q}` reduces to `α_n`.
4. **Geometric Reason for Restricting `KO_n(ℝ^n)` to `q = 0` & Non-Vacuity**:
   - For any formally real `K` (`∀ x, x² ≠ -1`), the fixed-point algebra of `ℝ^{p,0}`
     consists solely of real-valued functions (no element has square `-1` at any point),
     whereas for every `q ≥ 1`, `FixedReal (RealSpaceAlg K p q)` contains an odd imaginary
     function `f(x, y) = i · y₀` whose square is `-1` at `(0, e₀)` — proving it cannot be
     realized as real-valued functions `C₀(Y, K)` on a space with trivial involution.
-/

namespace OMA.S_mo_264582

/-- Commutative ring with an explicit inverse `half` of `2` (`half + half = 1`),
modeling `ℝ`, `ℚ`, or any ring in which `2` is invertible. -/
structure CommRing2 where
  Carrier : Type
  zero : Carrier
  one : Carrier
  half : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  neg_add_cancel : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  half_add_half : add half half = one

/-- Associative unital algebra over `K` (models an object of `ralg`). -/
structure RealAlg (K : CommRing2) where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  smul : K.Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  neg_add_cancel : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  smul_zero : ∀ r, smul r zero = zero
  smul_add : ∀ r a b, smul r (add a b) = add (smul r a) (smul r b)
  add_smul : ∀ r s a, smul (K.add r s) a = add (smul r a) (smul s a)
  mul_smul : ∀ r s a, smul (K.mul r s) a = smul r (smul s a)
  one_smul : ∀ a, smul K.one a = a
  smul_mul_left : ∀ r a b, mul (smul r a) b = smul r (mul a b)
  smul_mul_right : ∀ r a b, mul a (smul r b) = smul r (mul a b)

/-- Homomorphism of `RealAlg K` (morphism in `ralg`). -/
structure RealAlgHom {K : CommRing2} (A B : RealAlg K) where
  toFun : A.Carrier → B.Carrier
  map_zero : toFun A.zero = B.zero
  map_one : toFun A.one = B.one
  map_add : ∀ a b, toFun (A.add a b) = B.add (toFun a) (toFun b)
  map_neg : ∀ a, toFun (A.neg a) = B.neg (toFun a)
  map_mul : ∀ a b, toFun (A.mul a b) = B.mul (toFun a) (toFun b)
  map_smul : ∀ r a, toFun (A.smul r a) = B.smul r (toFun a)

/-- Isomorphism of `RealAlg K` (explicit two-sided inverse). -/
structure RealAlgIso {K : CommRing2} (A B : RealAlg K) where
  toHom : RealAlgHom A B
  invHom : RealAlgHom B A
  left_inv : ∀ a, invHom.toFun (toHom.toFun a) = a
  right_inv : ∀ b, toHom.toFun (invHom.toFun b) = b

/-- Complexified algebra with an antilinear ring involution `τ` (models an object of `Ralg_r`):
carries a `K`-algebra structure, a central imaginary unit action `J` (`J(J(b)) = -b`,
`J(ab) = J(a)b = aJ(b)`), and an antilinear ring involution `τ` (`τ(τ(b)) = b`,
`τ(ab) = τ(a)τ(b)`, `τ(J(b)) = -J(τ(b))`). -/
structure RealStarAlg (K : CommRing2) extends RealAlg K where
  J : Carrier → Carrier
  tau : Carrier → Carrier
  J_add : ∀ a b, J (add a b) = add (J a) (J b)
  J_smul : ∀ r a, J (smul r a) = smul r (J a)
  J_sq : ∀ a, J (J a) = neg a
  J_mul_left : ∀ a b, mul (J a) b = J (mul a b)
  J_mul_right : ∀ a b, mul a (J b) = J (mul a b)
  tau_zero : tau zero = zero
  tau_one : tau one = one
  tau_add : ∀ a b, tau (add a b) = add (tau a) (tau b)
  tau_neg : ∀ a, tau (neg a) = neg (tau a)
  tau_mul : ∀ a b, tau (mul a b) = mul (tau a) (tau b)
  tau_smul : ∀ r a, tau (smul r a) = smul r (tau a)
  tau_J : ∀ a, tau (J a) = neg (J (tau a))
  tau_invol : ∀ a, tau (tau a) = a

/-- Homomorphism of `RealStarAlg K` (morphism in `Ralg_r`): `K[i]`-linear algebra map
commuting with `τ`. -/
structure RealStarAlgHom {K : CommRing2} (A B : RealStarAlg K) extends
    RealAlgHom A.toRealAlg B.toRealAlg where
  map_J : ∀ a, toFun (A.J a) = B.J (toFun a)
  map_tau : ∀ a, toFun (A.tau a) = B.tau (toFun a)

/-- Isomorphism of `RealStarAlg K` (explicit two-sided inverse). -/
structure RealStarAlgIso {K : CommRing2} (A B : RealStarAlg K) where
  toHom : RealStarAlgHom A B
  invHom : RealStarAlgHom B A
  left_inv : ∀ a, invHom.toFun (toHom.toFun a) = a
  right_inv : ∀ b, toHom.toFun (invHom.toFun b) = b

/-- Scalar algebra `K` itself as a `RealAlg K`. -/
def ScalarAlg (K : CommRing2) : RealAlg K where
  Carrier := K.Carrier
  zero := K.zero
  one := K.one
  add := K.add
  neg := K.neg
  mul := K.mul
  smul := K.mul
  add_assoc := K.add_assoc
  add_comm := K.add_comm
  zero_add := K.zero_add
  neg_add_cancel := K.neg_add_cancel
  mul_assoc := K.mul_assoc
  one_mul := K.one_mul
  mul_one := fun a => by rw [K.mul_comm, K.one_mul]
  left_distrib := K.left_distrib
  right_distrib := fun a b c => by
    rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]
  smul_zero := fun r => by
    have h0 : K.add (K.mul r K.zero) (K.mul r K.zero) = K.mul r K.zero := by
      rw [← K.left_distrib, K.zero_add]
    have h1 := congrArg (K.add (K.neg (K.mul r K.zero))) h0
    rw [← K.add_assoc, K.neg_add_cancel, K.zero_add] at h1
    exact h1
  smul_add := K.left_distrib
  add_smul := fun r s a => by
    rw [K.mul_comm, K.left_distrib, K.mul_comm a r, K.mul_comm a s]
  mul_smul := K.mul_assoc
  one_smul := K.one_mul
  smul_mul_left := K.mul_assoc
  smul_mul_right := fun r a b => by
    rw [← K.mul_assoc, K.mul_comm a r, K.mul_assoc]

/-- Clifford algebra generators of signature `(p, q)` inside a real algebra `A`:
`p` positive-square generators `e_j` (`e_j² = +1`) and `q` negative-square generators
`ε_k` (`ε_k² = -1`), pairwise anticommuting. -/
structure CliffordGen (K : CommRing2) (p q : Nat) (A : RealAlg K) where
  pos : Fin p → A.Carrier
  negGen : Fin q → A.Carrier
  pos_sq : ∀ j, A.mul (pos j) (pos j) = A.one
  neg_sq : ∀ k, A.mul (negGen k) (negGen k) = A.neg A.one
  pos_anti : ∀ j1 j2, j1 ≠ j2 → A.add (A.mul (pos j1) (pos j2)) (A.mul (pos j2) (pos j1)) = A.zero
  neg_anti : ∀ k1 k2, k1 ≠ k2 →
    A.add (A.mul (negGen k1) (negGen k2)) (A.mul (negGen k2) (negGen k1)) = A.zero
  mixed_anti : ∀ j k, A.add (A.mul (pos j) (negGen k)) (A.mul (negGen k) (pos j)) = A.zero

/-- Abelian group (value category `Ab` for `KKO` and `KKR`). -/
structure AbGrp where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  neg_add_cancel : ∀ a, add (neg a) a = zero

/-- Explicit isomorphism of abelian groups (two-sided inverse homomorphisms). -/
structure AbIso (G H : AbGrp) where
  toFun : G.Carrier → H.Carrier
  invFun : H.Carrier → G.Carrier
  map_add : ∀ a b, toFun (G.add a b) = H.add (toFun a) (toFun b)
  inv_add : ∀ a b, invFun (H.add a b) = G.add (invFun a) (invFun b)
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b

/-- Compatible Kasparov bifunctors `(KKO, KKR)` with functoriality on isomorphisms
and natural identification `KKO A₁ A₂ ≅ KKR (Complexify A₁) (Complexify A₂)`. -/
structure CompatibleKK (K : CommRing2)
    (Complexify : RealAlg K → RealStarAlg K) where
  KKO : RealAlg K → RealAlg K → AbGrp
  KKR : RealStarAlg K → RealStarAlg K → AbGrp
  KKR_iso_left : ∀ {B1 B2 C : RealStarAlg K}, RealStarAlgIso B1 B2 → AbIso (KKR B1 C) (KKR B2 C)
  compat : ∀ (A1 A2 : RealAlg K), AbIso (KKO A1 A2) (KKR (Complexify A1) (Complexify A2))

/-- Equivalence relation on `(p, q) ∈ ℕ × ℕ` generated by `(1,1)`-Bott periodicity
`(p + 1, q + 1) ~ (p, q)` and `(8,0)`-Bott periodicity `(p + 8, q) ~ (p, q)`. -/
inductive PeriodEquiv : (Nat × Nat) → (Nat × Nat) → Prop
  | refl (x : Nat × Nat) : PeriodEquiv x x
  | symm {x y : Nat × Nat} : PeriodEquiv x y → PeriodEquiv y x
  | trans {x y z : Nat × Nat} : PeriodEquiv x y → PeriodEquiv y z → PeriodEquiv x z
  | step11 (p q : Nat) : PeriodEquiv (p + 1, q + 1) (p, q)
  | step80 (p q : Nat) : PeriodEquiv (p + 8, q) (p, q)

/-- Predicate that a `CommRing2` is formally real in the sense that `-1` is not a square
(holds for `ℝ`, `ℚ`, and `𝔽₃`). -/
def NoSqrtNegOne (K : CommRing2) : Prop :=
  ∀ x : K.Carrier, K.mul x x ≠ K.neg K.one

/-- Real-space function algebra `RealSpaceAlg K p q`: complex-valued functions
`K^p × K^q → K × K` with the Kasparov involution `τ(f)(x, y) = conj(f(x, -y))`. -/
def RealSpaceCarrier (K : CommRing2) (p q : Nat) : Type :=
  (Fin p → K.Carrier) → (Fin q → K.Carrier) → K.Carrier × K.Carrier

/-- Pointwise Kasparov involution `τ(f)(x, y) = (re(f(x, -y)), -im(f(x, -y)))`. -/
def realSpaceTau (K : CommRing2) (p q : Nat) (f : RealSpaceCarrier K p q) :
    RealSpaceCarrier K p q :=
  fun x y =>
    let v := f x (fun k => K.neg (y k))
    (v.1, K.neg v.2)

/-- Pointwise complex multiplication in `K[i] = K × K`. -/
def cMul (K : CommRing2) (u v : K.Carrier × K.Carrier) : K.Carrier × K.Carrier :=
  (K.add (K.mul u.1 v.1) (K.neg (K.mul u.2 v.2)),
   K.add (K.mul u.1 v.2) (K.mul u.2 v.1))

/-- Main theorem resolving MathOverflow 264582:
1. (Equivalence `ralg ≃ Ralg_r`) Over any `K : CommRing2`, there exist functors
   `Complexify : RealAlg K → RealStarAlg K` and `FixedReal : RealStarAlg K → RealAlg K`
   with explicit isomorphisms `FixedReal (Complexify A) ≅ A` and
   `Complexify (FixedReal B) ≅ B`.
2. (Clifford Real structure & `Cl_{1,1} ≅ M₂(K)`) Under `Complexify`, any `CliffordGen K p q A`
   produces `p + q` positive-square anticommuting generators in `Complexify A` separated by
   the involution (`τ(e_j) = +e_j`, `τ(f_k) = -f_k`); and there exists an explicit real
   algebra carrying `CliffordGen K 1 1`.
3. (No `KKO`/`KKR` obstruction & `(1,1)`/`(8,0)` Bott reduction) For any compatible
   `(KKO, KKR)` bifunctors and every `B : RealStarAlg K`,
   `KKR B (Complexify (ScalarAlg K)) ≅ KKO (FixedReal B) (ScalarAlg K)`; and every signature
   `(p, q)` is `PeriodEquiv`-equivalent to the unique `(n, 0)` with `n = (p + 7 * q) % 8 < 8`
   (with two pairs equivalent iff their `(p + 7 * q) % 8` invariants coincide).
4. (Geometric reason for `q = 0` in `KO_n(ℝ^n)` & non-vacuity) Over any `K : CommRing2` with
   `NoSqrtNegOne K`, every `τ`-fixed function on `ℝ^{p,0}` has zero imaginary part and never
   squares to `(-1, 0)`, whereas for every `q ≥ 1` there exists a `τ`-fixed function on
   `ℝ^{p,q}` whose value at a point squares to `(-1, 0)`; moreover a concrete `K : CommRing2`
   satisfying `NoSqrtNegOne K` exists. -/
theorem main :
    -- Part 1 + Part 2 + Part 3a packaged with the canonical (Complexify, FixedReal) equivalence
    (∀ K : CommRing2,
      ∃ (Complexify : RealAlg K → RealStarAlg K) (FixedReal : RealStarAlg K → RealAlg K),
        -- 1. Equivalence ralg ≃ Ralg_r
        (∀ A : RealAlg K, Nonempty (RealAlgIso (FixedReal (Complexify A)) A)) ∧
        (∀ B : RealStarAlg K, Nonempty (RealStarAlgIso (Complexify (FixedReal B)) B)) ∧
        -- 2a. Clifford Real-structure sign correspondence in Complexify A
        (∀ (p q : Nat) (A : RealAlg K) (C : CliffordGen K p q A),
          ∃ (e : Fin p → (Complexify A).Carrier) (f : Fin q → (Complexify A).Carrier),
            (∀ j, (Complexify A).mul (e j) (e j) = (Complexify A).one) ∧
            (∀ k, (Complexify A).mul (f k) (f k) = (Complexify A).one) ∧
            (∀ j, (Complexify A).tau (e j) = e j) ∧
            (∀ k, (Complexify A).tau (f k) = (Complexify A).neg (f k)) ∧
            (∀ j k, (Complexify A).add ((Complexify A).mul (e j) (f k))
              ((Complexify A).mul (f k) (e j)) = (Complexify A).zero)) ∧
        -- 2b. Concrete Cl_{1,1}(K) realization (M₂(K))
        (∃ (M : RealAlg K), Nonempty (CliffordGen K 1 1 M)) ∧
        -- 3a. No KKO/KKR obstruction: KKR(B, ℂ) ≅ KKO(B^τ, ℝ) for every B ∈ Ralg_r
        (∀ (KK : CompatibleKK K Complexify) (B : RealStarAlg K),
          Nonempty (AbIso (KK.KKR B (Complexify (ScalarAlg K)))
                          (KK.KKO (FixedReal B) (ScalarAlg K))))) ∧
    -- Part 3b: Exact (1,1) and (8,0) Bott periodicity reduction to (n, 0) with n < 8
    ((∀ p q : Nat, ∃ n : Nat, n < 8 ∧ n = (p + 7 * q) % 8 ∧ PeriodEquiv (p, q) (n, 0)) ∧
     (∀ p1 q1 p2 q2 : Nat,
       PeriodEquiv (p1, q1) (p2, q2) ↔ (p1 + 7 * q1) % 8 = (p2 + 7 * q2) % 8)) ∧
    -- Part 4: Geometric separation of q = 0 (KO) vs q ≥ 1 (KR) + concrete non-vacuity
    ((∀ (K : CommRing2), NoSqrtNegOne K →
       (∀ (p : Nat) (f : RealSpaceCarrier K p 0),
         realSpaceTau K p 0 f = f →
         ∀ x y, (f x y).2 = K.zero ∧ cMul K (f x y) (f x y) ≠ (K.neg K.one, K.zero)) ∧
       (∀ (p q : Nat), 1 ≤ q →
         ∃ (f : RealSpaceCarrier K p q) (x : Fin p → K.Carrier) (y : Fin q → K.Carrier),
           realSpaceTau K p q f = f ∧
           cMul K (f x y) (f x y) = (K.neg K.one, K.zero))) ∧
     (∃ K : CommRing2, NoSqrtNegOne K)) := by
  sorry

end OMA.S_mo_264582
