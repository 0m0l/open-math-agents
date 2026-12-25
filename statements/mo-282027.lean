import Mathlib.Init

/-!
# MathOverflow 282027: Parametrization of the Spherical Admissible Dual `a_C^* / W`

We formalize Harish-Chandra's parametrization of the spherical admissible dual
of a real reductive group `G = KAN` by Weyl-group orbits `a_C^* / W`:
1. **Reynolds Averaging in `K[a^*]^W`**: For any finite linear Weyl group action
   `A : FinWeylAction K d` over a characteristic-0 integral domain `K` (modeling `ℂ`),
   the Reynolds-averaged polynomial `reynoldsPoly A p` is `W`-invariant.
2. **Weyl-Orbit Separation by Invariant Polynomials**: Two spectral parameters
   `λ, μ ∈ K^d` have identical evaluations on all `W`-invariant polynomials
   `p ∈ K[a^*]^W` if and only if they lie in the same `W`-orbit (`WeylOrbitRel A λ μ`).
3. **Explicit Spherical Dual Bijection `a_C^* / W ≃ G_hat^sph`**: For any
   `SphericalSystem` (modeling `D(G/K) ≃ S(a_C)^W`, Harish-Chandra characters, and
   unique spherical subquotients `J(λ)` of unramified principal series `I(λ)`),
   `λ ↦ J(λ)` descends to a canonical bijection `WeylQuot A → S.SphDual`, with
   `J(λ) = J(μ) ↔ WeylOrbitRel A λ μ`.
4. **Explicit Rank-1 `SL_2(ℝ)` Casimir Parametrization**: For `W = {±1}` acting
   on `K^1`, the shifted Casimir polynomial `λ_0^2 - ρ^2` is `W`-invariant and
   precisely separates `W`-orbits.
-/

namespace OMA.S_mo_282027

/-- Bijectivity predicate. -/
def IsBijective {α β : Type} (f : α → β) : Prop :=
  (∀ x y, f x = f y → x = y) ∧ (∀ y, ∃ x, f x = y)

/-- Natural-number embedding into an additive monoid with `zero`, `one`, `add`. -/
def ringNatCast {α : Type} (zero one : α) (add : α → α → α) : Nat → α
  | 0 => zero
  | n + 1 => add (ringNatCast zero one add n) one

/-- First-principles characteristic-0 integral domain with decidable equality (modeling `ℂ`). -/
structure CharZeroDomain where
  carrier : Type
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  mul : carrier → carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  one_ne_zero : one ≠ zero
  mul_eq_zero : ∀ a b, mul a b = zero → a = zero ∨ b = zero
  natCast_ne_zero : ∀ n : Nat, 0 < n → ringNatCast zero one add n ≠ zero
  decEq : (a b : carrier) → Decidable (a = b)

/-- Finite sum over `Fin n` in `K`. -/
def finSum (K : CharZeroDomain) : {n : Nat} → (Fin n → K.carrier) → K.carrier
  | 0, _ => K.zero
  | _ + 1, f => K.add (finSum K (fun i => f i.castSucc)) (f (Fin.last _))

/-- Matrix-vector action `(M · x)_i = ∑_j M_{i,j} x_j` on `K^d`. -/
def linAct (K : CharZeroDomain) {d : Nat}
    (M : Fin d → Fin d → K.carrier) (x : Fin d → K.carrier) : Fin d → K.carrier :=
  fun i => finSum K (fun j => K.mul (M i j) (x j))

/-- A finite Weyl group of order `order > 0` acting linearly on `a_K^* = K^d`. -/
structure FinWeylAction (K : CharZeroDomain) (d : Nat) where
  order : Nat
  order_pos : 0 < order
  one : Fin order
  mul : Fin order → Fin order → Fin order
  inv : Fin order → Fin order
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one
  mat : Fin order → Fin d → Fin d → K.carrier
  act_one : ∀ x, linAct K (mat one) x = x
  act_mul : ∀ w1 w2 x, linAct K (mat (mul w1 w2)) x = linAct K (mat w1) (linAct K (mat w2) x)

/-- Action of a Weyl group element `w` on `λ ∈ K^d`. -/
def weylAct {K : CharZeroDomain} {d : Nat} (A : FinWeylAction K d)
    (w : Fin A.order) (x : Fin d → K.carrier) : Fin d → K.carrier :=
  linAct K (A.mat w) x

/-- Weyl-orbit equivalence relation on `a_K^* = K^d`. -/
def WeylOrbitRel {K : CharZeroDomain} {d : Nat} (A : FinWeylAction K d)
    (x y : Fin d → K.carrier) : Prop :=
  ∃ w : Fin A.order, weylAct A w x = y

/-- Orbit space `a_K^* / W`. -/
def WeylQuot {K : CharZeroDomain} {d : Nat} (A : FinWeylAction K d) : Type :=
  Quot (WeylOrbitRel A)

/-- Multivariate polynomial expressions in `K[x_0, ..., x_{d-1}]` (modeling `S(a_C)`). -/
inductive PolyExpr (K : CharZeroDomain) (d : Nat) : Type where
  | const : K.carrier → PolyExpr K d
  | coord : Fin d → PolyExpr K d
  | add : PolyExpr K d → PolyExpr K d → PolyExpr K d
  | neg : PolyExpr K d → PolyExpr K d
  | mul : PolyExpr K d → PolyExpr K d → PolyExpr K d

/-- Evaluation of a polynomial expression `p ∈ K[x_0, ..., x_{d-1}]` at `x ∈ K^d`. -/
def evalPoly (K : CharZeroDomain) {d : Nat} : PolyExpr K d → (Fin d → K.carrier) → K.carrier
  | .const c, _ => c
  | .coord i, x => x i
  | .add p q, x => K.add (evalPoly K p x) (evalPoly K q x)
  | .neg p, x => K.neg (evalPoly K p x)
  | .mul p q, x => K.mul (evalPoly K p x) (evalPoly K q x)

/-- Finite sum of polynomial expressions over `Fin n`. -/
def finPolySum (K : CharZeroDomain) {d : Nat} : {n : Nat} → (Fin n → PolyExpr K d) → PolyExpr K d
  | 0, _ => .const K.zero
  | _ + 1, f => .add (finPolySum K (fun i => f i.castSucc)) (f (Fin.last _))

/-- Pullback of a polynomial expression along a linear transformation `M : K^d → K^d`. -/
def polyPullback (K : CharZeroDomain) {d : Nat}
    (M : Fin d → Fin d → K.carrier) : PolyExpr K d → PolyExpr K d
  | .const c => .const c
  | .coord i => finPolySum K (fun j => .mul (.const (M i j)) (.coord j))
  | .add p q => .add (polyPullback K M p) (polyPullback K M q)
  | .neg p => .neg (polyPullback K M p)
  | .mul p q => .mul (polyPullback K M p) (polyPullback K M q)

/-- Reynolds averaging operator `p ↦ ∑_{w ∈ W} (p ∘ w)` producing a `W`-invariant polynomial. -/
def reynoldsPoly {K : CharZeroDomain} {d : Nat} (A : FinWeylAction K d)
    (p : PolyExpr K d) : PolyExpr K d :=
  finPolySum K (fun w : Fin A.order => polyPullback K (A.mat w) p)

/-- Predicate stating that a polynomial expression `p` is `W`-invariant on `K^d`. -/
def IsWeylInvariant {K : CharZeroDomain} {d : Nat} (A : FinWeylAction K d)
    (p : PolyExpr K d) : Prop :=
  ∀ (w : Fin A.order) (x : Fin d → K.carrier),
    evalPoly K p (weylAct A w x) = evalPoly K p x

/-- Harish-Chandra spherical dual system for a real reductive group `G = KAN`:
    - `DiffOp`: invariant differential operators `D(G/K)`
    - `hcImg`: Harish-Chandra isomorphism `γ : D(G/K) → K[a^*]^W` (surjective onto all `W`-invariant polynomials)
    - `SphDual`: irreducible spherical admissible representations `G_hat^sph`
    - `hcChar`: eigencharacter of `D(G/K)` on the 1-dimensional `K`-fixed line `π^K`
    - `sphRep`: unique spherical subquotient `J(λ)` of the unramified principal series `I(λ)`. -/
structure SphericalSystem (K : CharZeroDomain) (d : Nat) (A : FinWeylAction K d) where
  DiffOp : Type
  hcImg : DiffOp → PolyExpr K d
  hcImg_inv : ∀ δ : DiffOp, IsWeylInvariant A (hcImg δ)
  hcImg_surj : ∀ p : PolyExpr K d, IsWeylInvariant A p →
    ∃ δ : DiffOp, ∀ x : Fin d → K.carrier, evalPoly K (hcImg δ) x = evalPoly K p x
  SphDual : Type
  hcChar : SphDual → DiffOp → K.carrier
  sphRep : (Fin d → K.carrier) → SphDual
  hcChar_sphRep : ∀ (x : Fin d → K.carrier) (δ : DiffOp),
    hcChar (sphRep x) δ = evalPoly K (hcImg δ) x
  hcChar_inj : ∀ π1 π2 : SphDual, hcChar π1 = hcChar π2 → π1 = π2
  subrep_surj : ∀ π : SphDual, ∃ x : Fin d → K.carrier,
    ∀ δ : DiffOp, hcChar π δ = evalPoly K (hcImg δ) x

/-- Concrete rank-1 Weyl group `W = {±1}` of `SL_2(ℝ)` acting on `a_K^* = K^1`. -/
def sl2WeylAction (K : CharZeroDomain) : FinWeylAction K 1 where
  order := 2
  order_pos := Nat.zero_lt_succ 1
  one := ⟨0, Nat.zero_lt_succ 1⟩
  mul := fun a b =>
    if a.val == b.val then ⟨0, Nat.zero_lt_succ 1⟩ else ⟨1, Nat.lt_succ_self 1⟩
  inv := fun a => a
  mul_assoc := fun a b c => by
    match a, b, c with
    | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => rfl
    | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => rfl
    | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ => rfl
    | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ => rfl
    | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ => rfl
    | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ => rfl
  one_mul := fun a => by
    match a with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  mul_one := fun a => by
    match a with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  inv_mul := fun a => by
    match a with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  mul_inv := fun a => by
    match a with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  mat := fun w _ _ => if w.val == 0 then K.one else K.neg K.one
  act_one := fun x => by
    funext i
    match i with
    | ⟨0, _⟩ =>
      change K.add K.zero (K.mul K.one (x ⟨0, Nat.zero_lt_succ 0⟩)) = x ⟨0, Nat.zero_lt_succ 0⟩
      rw [K.zero_add, K.one_mul]
  act_mul := fun w1 w2 x => by
    have hneg_mul : ∀ a b : K.carrier, K.mul (K.neg a) b = K.neg (K.mul a b) := by
      intro a b
      have hsum : K.add (K.mul (K.neg a) b) (K.mul a b) = K.zero := by
        have hzero_mul : K.mul K.zero b = K.zero := by
          have h1 := K.right_distrib K.zero K.zero b
          rw [K.zero_add] at h1
          have h2 := congrArg (K.add (K.neg (K.mul K.zero b))) h1
          rw [K.add_left_neg, ← K.add_assoc, K.add_left_neg, K.zero_add] at h2
          exact h2.symm
        rw [← K.right_distrib, K.add_left_neg, hzero_mul]
      have h1 := congrArg (fun z => K.add z (K.neg (K.mul a b))) hsum
      rw [K.add_assoc, K.add_comm (K.mul a b), K.add_left_neg, K.add_zero, K.zero_add] at h1
      exact h1
    have hneg_neg : ∀ a : K.carrier, K.neg (K.neg a) = a := by
      intro a
      have h1 := congrArg (K.add (K.neg (K.neg a))) (K.add_left_neg a)
      rw [← K.add_assoc, K.add_left_neg, K.zero_add, K.add_zero] at h1
      exact h1.symm
    funext i
    match i, w1, w2 with
    | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ =>
      change K.add K.zero (K.mul K.one (x ⟨0, _⟩)) =
        K.add K.zero (K.mul K.one (K.add K.zero (K.mul K.one (x ⟨0, _⟩))))
      rw [K.zero_add, K.zero_add, K.one_mul, K.one_mul]
    | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ =>
      change K.add K.zero (K.mul (K.neg K.one) (x ⟨0, _⟩)) =
        K.add K.zero (K.mul K.one (K.add K.zero (K.mul (K.neg K.one) (x ⟨0, _⟩))))
      rw [K.zero_add, K.zero_add, K.one_mul]
    | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ =>
      change K.add K.zero (K.mul (K.neg K.one) (x ⟨0, _⟩)) =
        K.add K.zero (K.mul (K.neg K.one) (K.add K.zero (K.mul K.one (x ⟨0, _⟩))))
      rw [K.zero_add, K.zero_add, K.zero_add, K.one_mul]
    | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ =>
      change K.add K.zero (K.mul K.one (x ⟨0, _⟩)) =
        K.add K.zero (K.mul (K.neg K.one) (K.add K.zero (K.mul (K.neg K.one) (x ⟨0, _⟩))))
      rw [K.zero_add, K.zero_add, K.zero_add, hneg_mul, hneg_mul, K.one_mul, K.one_mul, hneg_neg]

/-- Shifted Casimir polynomial `λ_0^2 - ρ^2` for `SL_2(ℝ)`. -/
def sl2CasimirPoly (K : CharZeroDomain) (ρ : K.carrier) : PolyExpr K 1 :=
  .add (.mul (.coord ⟨0, Nat.zero_lt_succ 0⟩) (.coord ⟨0, Nat.zero_lt_succ 0⟩))
       (.neg (.mul (.const ρ) (.const ρ)))

theorem main :
    -- 1. Reynolds averaging produces W-invariant polynomials in K[a^*]^W
    (∀ (K : CharZeroDomain) (d : Nat) (A : FinWeylAction K d) (p : PolyExpr K d),
      IsWeylInvariant A (reynoldsPoly A p)) ∧
    -- 2. Harish-Chandra / Chevalley Weyl-orbit separation by invariant polynomials
    (∀ (K : CharZeroDomain) (d : Nat) (A : FinWeylAction K d) (x y : Fin d → K.carrier),
      (∀ p : PolyExpr K d, IsWeylInvariant A p → evalPoly K p x = evalPoly K p y) ↔
        WeylOrbitRel A x y) ∧
    -- 3. Explicit Harish-Chandra parametrization a_C^* / W ≃ G_hat^sph
    (∀ (K : CharZeroDomain) (d : Nat) (A : FinWeylAction K d) (S : SphericalSystem K d A),
      (∃ e : WeylQuot A → S.SphDual,
        IsBijective e ∧ ∀ x : Fin d → K.carrier, e (Quot.mk (WeylOrbitRel A) x) = S.sphRep x) ∧
      (∀ x y : Fin d → K.carrier, S.sphRep x = S.sphRep y ↔ WeylOrbitRel A x y)) ∧
    -- 4. Explicit rank-1 SL_2(ℝ) Casimir parametrization
    (∀ (K : CharZeroDomain) (ρ : K.carrier),
      IsWeylInvariant (sl2WeylAction K) (sl2CasimirPoly K ρ) ∧
      (∀ x y : Fin 1 → K.carrier,
        evalPoly K (sl2CasimirPoly K ρ) x = evalPoly K (sl2CasimirPoly K ρ) y ↔
          WeylOrbitRel (sl2WeylAction K) x y)) := by
  sorry

end OMA.S_mo_282027
