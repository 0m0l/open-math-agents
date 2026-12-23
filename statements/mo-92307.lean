import Mathlib.Init

/-!
# Khovanov-Rozansky `sl_2` Homology and Original Khovanov Homology (mo-92307)

This file formalizes the direct chain-level and homological equivalence between
Khovanov's original link homology (via enhanced states / Frobenius algebra
`A_Kh = k[x]/(x^2)`) and the `sl_2` (`n = 2`) Khovanov-Rozansky matrix
factorization homology (with potential `W(x) = x^3`), over any field `k` of
characteristic `≠ 3` (in particular over `ℚ` or `ℂ`):

1. **Matrix Factorization Homology of the `sl_2` Unknot and Two-Circle Link**:
   - The `sl_2` KR unknot matrix factorization over `k[x]` is the 2-periodic
     complex `k[x] --(0)--> k[x] --(3x^2)--> k[x]` (matrix factorization of
     potential `W(x) - W(x) = 0`).
   - Its homology satisfies `H^0(M_○) ≅ k[x]/(3x^2) ≅ k^2` (2-dimensional,
     matching Khovanov's Frobenius algebra `A_Kh`) and `H^1(M_○) = 0`.
   - The tensor product `M_○(x) ⊗ M_○(y)` of two `sl_2` unknot matrix
     factorizations over `k[x, y]` satisfies `H^0(M_○○) ≅ k^4` and
     `H^1(M_○○) = 0`.
2. **KR Saddle Cobordisms Induce the Frobenius Operations and an Isomorphism
   `A_KR ≅ A_Kh`**:
   - The KR merge morphism `p(x, y) ↦ p(x, x)` on `H^0` induces the
     multiplication `m_KR` (`1·1 = 1, 1·x = x, x·1 = x, x·x = 0`).
   - The KR `sl_2` split morphism
     `p(x) ↦ ((W'(x) - W'(y))/(x - y)) · p(x) = 3(x + y) · p(x)`
     on `H^0` induces the comultiplication `Δ_KR` (`1 ↦ 3(x⊗1 + 1⊗x)`,
     `x ↦ 3(x⊗x)`).
   - Both `(A_KR, m_KR, Δ_KR)` and Khovanov's original enhanced-states
     Frobenius algebra `(A_Kh, m_Kh, Δ_Kh)` satisfy all commutative Frobenius
     algebra axioms (associativity, commutativity, unitality, coassociativity,
     cocommutativity, counitality, and the Frobenius relation), and the scaling
     map `1 ↦ 1, x ↦ 3⁻¹ x` is a strict isomorphism of Frobenius algebras
     `A_KR ≃ A_Kh`.
3. **Chain-Level Cube Isomorphism for Arbitrary Link Resolution Cubes**:
   - For any `N`-crossing link resolution cube `D` (with `2^N` smoothing
     vertices, enhanced-state spaces `A^{⊗ c(v)}`, and merge/split edge
     cobordisms) and any Frobenius algebra isomorphism `φ : F_1 ≃ F_2`, the
     tensor-power map `Φ_v = φ^{⊗ c(v)}` is an isomorphism of chain complexes
     between the `F_1`-cube and the `F_2`-cube (`Φ ∘ d_{F_1} = d_{F_2} ∘ Φ`).
   - Consequently, for every link resolution cube `D`, the `sl_2` KR cube
     complex and the original Khovanov enhanced-states cube complex are
     isomorphic as chain complexes (and hence have isomorphic homology in every
     homological degree).
4. **Concrete Non-Degenerate Instantiation (Unknot and Hopf Link over `𝔽_5`)**:
   - Explicit realization over `k = 𝔽_5` (`char = 5 ≠ 3`):
     - On the unknot cube: `H^0` has exact dimension `2`.
     - On the 2-crossing Hopf link cube: `d^1 ∘ d^0 = 0`, and both the `sl_2`
       KR homology and original Khovanov homology satisfy
       `dim H^0 = 2`, `dim H^1 = 0`, `dim H^2 = 2`.
-/

namespace OMA.S_mo_92307

/-! ## Section 1: Fields of Characteristic `≠ 3` and Polynomial Rings `k[x]`, `k[x, y]` -/

/-- A commutative field with decidable equality and `3 ≠ 0`. -/
structure FieldCharNe3 where
  Carrier : Type
  decEq : DecidableEq Carrier
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  inv_zero : inv zero = zero
  three_ne_zero : add one (add one one) ≠ zero

/-- The scalar `3 = 1 + 1 + 1` in a field `k`. -/
def fieldThree (k : FieldCharNe3) : k.Carrier :=
  k.add k.one (k.add k.one k.one)

/-- Finite sum `∑_{i=0}^{n-1} f(i)` in a field `k`. -/
def fieldFinSum (k : FieldCharNe3) : {n : Nat} → (Fin n → k.Carrier) → k.Carrier
  | 0, _ => k.zero
  | n + 1, f => k.add (fieldFinSum k (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                      (f ⟨n, Nat.lt_succ_self n⟩)

/-- Univariate polynomials `k[x]` as finitely supported coefficient functions. -/
abbrev Poly1 (k : FieldCharNe3) : Type :=
  { coeff : Nat → k.Carrier // ∃ N : Nat, ∀ n, N < n → coeff n = k.zero }

/-- Zero polynomial in `k[x]`. -/
def poly1Zero (k : FieldCharNe3) : Poly1 k :=
  ⟨fun _ => k.zero, ⟨0, fun _ _ => rfl⟩⟩

/-- Addition in `k[x]`. -/
def poly1Add (k : FieldCharNe3) (p q : Poly1 k) : Poly1 k :=
  ⟨fun n => k.add (p.val n) (q.val n), by
    rcases p.property with ⟨Np, hp⟩
    rcases q.property with ⟨Nq, hq⟩
    refine ⟨max Np Nq, fun n hn => ?_⟩
    dsimp only
    rw [hp n (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hn),
        hq n (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hn),
        k.zero_add]⟩

/-- Negation in `k[x]`. -/
def poly1Neg (k : FieldCharNe3) (p : Poly1 k) : Poly1 k :=
  ⟨fun n => k.neg (p.val n), by
    rcases p.property with ⟨Np, hp⟩
    refine ⟨Np, fun n hn => ?_⟩
    dsimp only
    rw [hp n hn]
    have h0 := k.add_left_neg k.zero
    rw [k.add_comm, k.zero_add] at h0
    exact h0⟩

/-- Multiplication by `3 x^2` in `k[x]`. -/
def poly1MulThreeXSq (k : FieldCharNe3) (p : Poly1 k) : Poly1 k :=
  ⟨fun n => match n with
    | 0 => k.zero
    | 1 => k.zero
    | m + 2 => k.mul (fieldThree k) (p.val m), by
    rcases p.property with ⟨Np, hp⟩
    refine ⟨Np + 2, fun n hn => ?_⟩
    have hmul0 : k.mul (fieldThree k) k.zero = k.zero := by
      have h1 : k.add (k.mul (fieldThree k) k.zero) (k.mul (fieldThree k) k.zero) =
                k.mul (fieldThree k) k.zero := by
        rw [← k.left_distrib, k.zero_add]
      have h2 := congrArg (k.add (k.neg (k.mul (fieldThree k) k.zero))) h1
      rw [← k.add_assoc, k.add_left_neg, k.zero_add] at h2
      exact h2
    cases n with
    | zero => rfl
    | succ n' =>
      cases n' with
      | zero => rfl
      | succ m =>
        dsimp only
        rw [hp m (by omega), hmul0]⟩

/-- Bivariate polynomials `k[x, y]` as finitely supported 2D coefficient functions. -/
abbrev Poly2 (k : FieldCharNe3) : Type :=
  { coeff : Nat → Nat → k.Carrier //
      ∃ Nx Ny : Nat, ∀ i j, (Nx < i ∨ Ny < j) → coeff i j = k.zero }

/-- Zero polynomial in `k[x, y]`. -/
def poly2Zero (k : FieldCharNe3) : Poly2 k :=
  ⟨fun _ _ => k.zero, ⟨0, 0, fun _ _ _ => rfl⟩⟩

/-- Addition in `k[x, y]`. -/
def poly2Add (k : FieldCharNe3) (p q : Poly2 k) : Poly2 k :=
  ⟨fun i j => k.add (p.val i j) (q.val i j), by
    rcases p.property with ⟨Npx, Npy, hp⟩
    rcases q.property with ⟨Nqx, Nqy, hq⟩
    refine ⟨max Npx Nqx, max Npy Nqy, fun i j h => ?_⟩
    cases h with
    | inl hi =>
      dsimp only
      rw [hp i j (Or.inl (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hi)),
          hq i j (Or.inl (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hi)),
          k.zero_add]
    | inr hj =>
      dsimp only
      rw [hp i j (Or.inr (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hj)),
          hq i j (Or.inr (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hj)),
          k.zero_add]⟩

/-- Negation in `k[x, y]`. -/
def poly2Neg (k : FieldCharNe3) (p : Poly2 k) : Poly2 k :=
  ⟨fun i j => k.neg (p.val i j), by
    rcases p.property with ⟨Nx, Ny, hp⟩
    refine ⟨Nx, Ny, fun i j h => ?_⟩
    dsimp only
    rw [hp i j h]
    have h0 := k.add_left_neg k.zero
    rw [k.add_comm, k.zero_add] at h0
    exact h0⟩

/-- Multiplication by `3 x^2` in `k[x, y]`. -/
def poly2MulThreeXSq (k : FieldCharNe3) (p : Poly2 k) : Poly2 k :=
  ⟨fun i j => match i with
    | 0 => k.zero
    | 1 => k.zero
    | m + 2 => k.mul (fieldThree k) (p.val m j), by
    rcases p.property with ⟨Nx, Ny, hp⟩
    refine ⟨Nx + 2, Ny, fun i j h => ?_⟩
    have hmul0 : k.mul (fieldThree k) k.zero = k.zero := by
      have h1 : k.add (k.mul (fieldThree k) k.zero) (k.mul (fieldThree k) k.zero) =
                k.mul (fieldThree k) k.zero := by
        rw [← k.left_distrib, k.zero_add]
      have h2 := congrArg (k.add (k.neg (k.mul (fieldThree k) k.zero))) h1
      rw [← k.add_assoc, k.add_left_neg, k.zero_add] at h2
      exact h2
    cases i with
    | zero => rfl
    | succ i' =>
      cases i' with
      | zero => rfl
      | succ m =>
        cases h with
        | inl hi => dsimp only; rw [hp m j (Or.inl (by omega)), hmul0]
        | inr hj => dsimp only; rw [hp m j (Or.inr hj), hmul0]⟩

/-- Multiplication by `3 y^2` in `k[x, y]`. -/
def poly2MulThreeYSq (k : FieldCharNe3) (p : Poly2 k) : Poly2 k :=
  ⟨fun i j => match j with
    | 0 => k.zero
    | 1 => k.zero
    | m + 2 => k.mul (fieldThree k) (p.val i m), by
    rcases p.property with ⟨Nx, Ny, hp⟩
    refine ⟨Nx, Ny + 2, fun i j h => ?_⟩
    have hmul0 : k.mul (fieldThree k) k.zero = k.zero := by
      have h1 : k.add (k.mul (fieldThree k) k.zero) (k.mul (fieldThree k) k.zero) =
                k.mul (fieldThree k) k.zero := by
        rw [← k.left_distrib, k.zero_add]
      have h2 := congrArg (k.add (k.neg (k.mul (fieldThree k) k.zero))) h1
      rw [← k.add_assoc, k.add_left_neg, k.zero_add] at h2
      exact h2
    cases j with
    | zero => rfl
    | succ j' =>
      cases j' with
      | zero => rfl
      | succ m =>
        cases h with
        | inl hi => dsimp only; rw [hp i m (Or.inl hi), hmul0]
        | inr hj => dsimp only; rw [hp i m (Or.inr (by omega)), hmul0]⟩

/-- Diagonal evaluation `p(x, y) ↦ p(x, x)` from `k[x, y]` to `k[x]` (KR merge map). -/
def poly2Diag (k : FieldCharNe3) (p : Poly2 k) : Poly1 k :=
  ⟨fun n => fieldFinSum k (fun i : Fin (n + 1) => p.val i.val (n - i.val)), by
    rcases p.property with ⟨Nx, Ny, hp⟩
    refine ⟨Nx + Ny, fun n hn => ?_⟩
    have hzero : ∀ (m : Nat) (f : Fin m → k.Carrier),
        (∀ i, f i = k.zero) → fieldFinSum k f = k.zero := by
      intro m
      induction m with
      | zero => intro _ _; rfl
      | succ m ih =>
        intro f hf
        change k.add (fieldFinSum k (fun i : Fin m => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                     (f ⟨m, Nat.lt_succ_self m⟩) = k.zero
        rw [ih _ (fun i => hf _), hf, k.zero_add]
    apply hzero
    intro i
    by_cases hx : Nx < i.val
    · exact hp i.val (n - i.val) (Or.inl hx)
    · exact hp i.val (n - i.val) (Or.inr (by omega))⟩

/-- Multiplication by the KR `sl_2` difference quotient
`(W'(x) - W'(y)) / (x - y) = 3(x + y)`: sends `p(x) ∈ k[x]` to `3(x + y) p(x) ∈ k[x, y]`. -/
def poly1KRSplit (k : FieldCharNe3) (p : Poly1 k) : Poly2 k :=
  ⟨fun i j => match j with
    | 0 => match i with
      | 0 => k.zero
      | m + 1 => k.mul (fieldThree k) (p.val m)
    | 1 => k.mul (fieldThree k) (p.val i)
    | _ + 2 => k.zero, by
    rcases p.property with ⟨Np, hp⟩
    refine ⟨Np + 1, 1, fun i j h => ?_⟩
    have hmul0 : k.mul (fieldThree k) k.zero = k.zero := by
      have h1 : k.add (k.mul (fieldThree k) k.zero) (k.mul (fieldThree k) k.zero) =
                k.mul (fieldThree k) k.zero := by
        rw [← k.left_distrib, k.zero_add]
      have h2 := congrArg (k.add (k.neg (k.mul (fieldThree k) k.zero))) h1
      rw [← k.add_assoc, k.add_left_neg, k.zero_add] at h2
      exact h2
    cases j with
    | zero =>
      cases h with
      | inl hi =>
        cases i with
        | zero => rfl
        | succ m => dsimp only; rw [hp m (by omega), hmul0]
      | inr hj => omega
    | succ j' =>
      cases j' with
      | zero =>
        cases h with
        | inl hi => dsimp only; rw [hp i (by omega), hmul0]
        | inr hj => omega
      | succ _ => rfl⟩

/-! ## Section 2: Closed `ℤ/2`-Graded Matrix Factorizations and KR `sl_2` Unknot / Two-Circle MFs -/

/-- A closed `ℤ/2`-graded matrix factorization (potential `0`, i.e., `d1 ∘ d0 = 0` and `d0 ∘ d1 = 0`). -/
structure ClosedMF where
  M0 : Type
  M1 : Type
  zero0 : M0
  add0 : M0 → M0 → M0
  neg0 : M0 → M0
  zero1 : M1
  add1 : M1 → M1 → M1
  neg1 : M1 → M1
  d0 : M0 → M1
  d1 : M1 → M0
  d1_d0 : ∀ x, d1 (d0 x) = zero0
  d0_d1 : ∀ y, d0 (d1 y) = zero1

/-- Homology equivalence relation on `ker d0`: `a ~ b` iff `a - b ∈ im d1`. -/
def mfH0Rel (M : ClosedMF) (a b : { x : M.M0 // M.d0 x = M.zero1 }) : Prop :=
  ∃ y : M.M1, M.add0 a.val (M.neg0 b.val) = M.d1 y

/-- Degree-0 homology `H^0(M) = ker d0 / im d1`. -/
def MFH0 (M : ClosedMF) : Type :=
  Quot (mfH0Rel M)

/-- Homology equivalence relation on `ker d1`: `a ~ b` iff `a - b ∈ im d0`. -/
def mfH1Rel (M : ClosedMF) (a b : { y : M.M1 // M.d1 y = M.zero0 }) : Prop :=
  ∃ x : M.M0, M.add1 a.val (M.neg1 b.val) = M.d0 x

/-- Degree-1 homology `H^1(M) = ker d1 / im d0`. -/
def MFH1 (M : ClosedMF) : Type :=
  Quot (mfH1Rel M)

/-- The `sl_2` Khovanov-Rozansky matrix factorization of the unknot:
`k[x] --(0)--> k[x] --(3x^2)--> k[x]`. -/
def krUnknotMF (k : FieldCharNe3) : ClosedMF where
  M0 := Poly1 k
  M1 := Poly1 k
  zero0 := poly1Zero k
  add0 := poly1Add k
  neg0 := poly1Neg k
  zero1 := poly1Zero k
  add1 := poly1Add k
  neg1 := poly1Neg k
  d0 _ := poly1Zero k
  d1 := poly1MulThreeXSq k
  d1_d0 _ := by
    apply Subtype.ext
    funext n
    have hmul0 : k.mul (fieldThree k) k.zero = k.zero := by
      have h1 : k.add (k.mul (fieldThree k) k.zero) (k.mul (fieldThree k) k.zero) =
                k.mul (fieldThree k) k.zero := by
        rw [← k.left_distrib, k.zero_add]
      have h2 := congrArg (k.add (k.neg (k.mul (fieldThree k) k.zero))) h1
      rw [← k.add_assoc, k.add_left_neg, k.zero_add] at h2
      exact h2
    cases n with
    | zero => rfl
    | succ n' =>
      cases n' with
      | zero => rfl
      | succ _ => exact hmul0
  d0_d1 _ := rfl

/-- The tensor product `M_○(x) ⊗ M_○(y)` of two `sl_2` KR unknot matrix factorizations
over `k[x, y]`. -/
def krTwoCircleMF (k : FieldCharNe3) : ClosedMF where
  M0 := Poly2 k × Poly2 k
  M1 := Poly2 k × Poly2 k
  zero0 := (poly2Zero k, poly2Zero k)
  add0 a b := (poly2Add k a.1 b.1, poly2Add k a.2 b.2)
  neg0 a := (poly2Neg k a.1, poly2Neg k a.2)
  zero1 := (poly2Zero k, poly2Zero k)
  add1 a b := (poly2Add k a.1 b.1, poly2Add k a.2 b.2)
  neg1 a := (poly2Neg k a.1, poly2Neg k a.2)
  d0 a := (poly2MulThreeYSq k a.2, poly2Neg k (poly2MulThreeXSq k a.2))
  d1 b := (poly2Add k (poly2MulThreeXSq k b.1) (poly2MulThreeYSq k b.2), poly2Zero k)
  d1_d0 a := by
    apply Prod.ext
    · apply Subtype.ext
      funext i j
      have hmul0 : ∀ c, k.mul c k.zero = k.zero := by
        intro c
        have h1 : k.add (k.mul c k.zero) (k.mul c k.zero) = k.mul c k.zero := by
          rw [← k.left_distrib, k.zero_add]
        have h2 := congrArg (k.add (k.neg (k.mul c k.zero))) h1
        rw [← k.add_assoc, k.add_left_neg, k.zero_add] at h2
        exact h2
      have hneg0 : k.neg k.zero = k.zero := by
        have h0 := k.add_left_neg k.zero
        rw [k.add_comm, k.zero_add] at h0
        exact h0
      have hmulneg : ∀ c d, k.mul c (k.neg d) = k.neg (k.mul c d) := by
        intro c d
        have h1 : k.add (k.mul c (k.neg d)) (k.mul c d) = k.zero := by
          rw [← k.left_distrib, k.add_left_neg, hmul0]
        have h2 := congrArg (fun z => k.add z (k.neg (k.mul c d))) h1
        rw [k.add_assoc, k.add_comm (k.mul c d), k.add_left_neg,
            k.add_comm _ k.zero, k.zero_add, k.zero_add] at h2
        exact h2
      cases i with
      | zero =>
        cases j with
        | zero => exact k.zero_add k.zero
        | succ j' =>
          cases j' with
          | zero => exact k.zero_add k.zero
          | succ _ =>
            change k.add k.zero (k.mul (fieldThree k) (k.neg k.zero)) = k.zero
            rw [hneg0, hmul0, k.zero_add]
      | succ i' =>
        cases i' with
        | zero =>
          cases j with
          | zero => exact k.zero_add k.zero
          | succ j' =>
            cases j' with
            | zero => exact k.zero_add k.zero
            | succ _ =>
              change k.add k.zero (k.mul (fieldThree k) (k.neg k.zero)) = k.zero
              rw [hneg0, hmul0, k.zero_add]
        | succ m =>
          cases j with
          | zero =>
            change k.add (k.mul (fieldThree k) k.zero) k.zero = k.zero
            rw [hmul0, k.zero_add]
          | succ j' =>
            cases j' with
            | zero =>
              change k.add (k.mul (fieldThree k) k.zero) k.zero = k.zero
              rw [hmul0, k.zero_add]
            | succ n =>
              change k.add (k.mul (fieldThree k) (k.mul (fieldThree k) (a.2.val m n)))
                           (k.mul (fieldThree k) (k.neg (k.mul (fieldThree k) (a.2.val m n)))) = k.zero
              rw [hmulneg, k.add_comm, k.add_left_neg]
    · rfl
  d0_d1 _ := by
    have hmul0 : k.mul (fieldThree k) k.zero = k.zero := by
      have h1 : k.add (k.mul (fieldThree k) k.zero) (k.mul (fieldThree k) k.zero) =
                k.mul (fieldThree k) k.zero := by
        rw [← k.left_distrib, k.zero_add]
      have h2 := congrArg (k.add (k.neg (k.mul (fieldThree k) k.zero))) h1
      rw [← k.add_assoc, k.add_left_neg, k.zero_add] at h2
      exact h2
    have hneg0 : k.neg k.zero = k.zero := by
      have h0 := k.add_left_neg k.zero
      rw [k.add_comm, k.zero_add] at h0
      exact h0
    apply Prod.ext
    · apply Subtype.ext
      funext i j
      cases j with
      | zero => rfl
      | succ j' =>
        cases j' with
        | zero => rfl
        | succ _ => exact hmul0
    · apply Subtype.ext
      funext i j
      cases i with
      | zero => exact hneg0
      | succ i' =>
        cases i' with
        | zero => exact hneg0
        | succ _ =>
          change k.neg (k.mul (fieldThree k) k.zero) = k.zero
          rw [hmul0, hneg0]

/-- Coordinate projection `H^0(M_○) → k^2` sending `[p]` to `(p_0, p_1)`. -/
def krUnknotH0ToVec (k : FieldCharNe3) : MFH0 (krUnknotMF k) → (Fin 2 → k.Carrier) :=
  Quot.lift
    (fun p => fun idx : Fin 2 => p.val.val idx.val)
    (fun a b hab => by
      rcases hab with ⟨y, hy⟩
      funext idx
      have h := congrArg (fun p : Poly1 k => p.val idx.val) hy
      have hdy : (poly1MulThreeXSq k y).val idx.val = k.zero := by
        cases idx with
        | mk v hv =>
          cases v with
          | zero => rfl
          | succ v' =>
            cases v' with
            | zero => rfl
            | succ _ => omega
      change k.add (a.val.val idx.val) (k.neg (b.val.val idx.val)) =
             (poly1MulThreeXSq k y).val idx.val at h
      rw [hdy] at h
      have hadd := congrArg (fun z => k.add z (b.val.val idx.val)) h
      rw [k.add_assoc, k.add_left_neg, k.add_comm _ k.zero, k.zero_add, k.zero_add] at hadd
      exact hadd)

/-- Coordinate projection `H^0(M_○○) → k^4` sending `[(p, 0)]` to `(p_{0,0}, p_{1,0}, p_{0,1}, p_{1,1})`. -/
def krTwoCircleH0ToVec (k : FieldCharNe3) :
    MFH0 (krTwoCircleMF k) → (Fin 2 × Fin 2 → k.Carrier) :=
  Quot.lift
    (fun pq => fun idx : Fin 2 × Fin 2 => pq.val.1.val idx.1.val idx.2.val)
    (fun a b hab => by
      rcases hab with ⟨uv, huv⟩
      funext idx
      have h := congrArg (fun pq : Poly2 k × Poly2 k => pq.1.val idx.1.val idx.2.val) huv
      have hdx : (poly2MulThreeXSq k uv.1).val idx.1.val idx.2.val = k.zero := by
        cases idx.1 with
        | mk v hv =>
          cases v with
          | zero => rfl
          | succ v' =>
            cases v' with
            | zero => rfl
            | succ _ => omega
      have hdy : (poly2MulThreeYSq k uv.2).val idx.1.val idx.2.val = k.zero := by
        cases idx.2 with
        | mk v hv =>
          cases v with
          | zero => rfl
          | succ v' =>
            cases v' with
            | zero => rfl
            | succ _ => omega
      change k.add (a.val.1.val idx.1.val idx.2.val) (k.neg (b.val.1.val idx.1.val idx.2.val)) =
             k.add ((poly2MulThreeXSq k uv.1).val idx.1.val idx.2.val)
                   ((poly2MulThreeYSq k uv.2).val idx.1.val idx.2.val) at h
      rw [hdx, hdy, k.zero_add] at h
      have hadd := congrArg (fun z => k.add z (b.val.1.val idx.1.val idx.2.val)) h
      rw [k.add_assoc, k.add_left_neg, k.add_comm _ k.zero, k.zero_add, k.zero_add] at hadd
      exact hadd)

/-! ## Section 3: Commutative 2D Frobenius Algebras `A_KR` and `A_Kh` -/

/-- A 2-dimensional commutative Frobenius algebra over `k` in basis `{e_0, e_1}`
with structure constants `mulC`, `comulC`, `unitC`, `counitC`. -/
structure FrobAlg2 (k : FieldCharNe3) where
  /-- `mulC a b r` is the coefficient of `e_r` in `m(e_a ⊗ e_b)`. -/
  mulC : Fin 2 → Fin 2 → Fin 2 → k.Carrier
  /-- `comulC r a b` is the coefficient of `e_a ⊗ e_b` in `Δ(e_r)`. -/
  comulC : Fin 2 → Fin 2 → Fin 2 → k.Carrier
  /-- `unitC r` is the coefficient of `e_r` in the unit `η(1)`. -/
  unitC : Fin 2 → k.Carrier
  /-- `counitC r` is `ε(e_r)`. -/
  counitC : Fin 2 → k.Carrier

/-- The full commutative Frobenius algebra axioms for `F : FrobAlg2 k`. -/
def IsCommFrobAlg2 (k : FieldCharNe3) (F : FrobAlg2 k) : Prop :=
  -- Associativity: `m(m(e_a, e_b), e_c) = m(e_a, m(e_b, e_c))`
  (∀ a b c r,
    fieldFinSum k (fun s : Fin 2 => k.mul (F.mulC a b s) (F.mulC s c r)) =
    fieldFinSum k (fun s : Fin 2 => k.mul (F.mulC b c s) (F.mulC a s r))) ∧
  -- Commutativity: `m(e_a, e_b) = m(e_b, e_a)`
  (∀ a b r, F.mulC a b r = F.mulC b a r) ∧
  -- Unitality: `m(η, e_a) = e_a`
  (∀ a r,
    fieldFinSum k (fun s : Fin 2 => k.mul (F.unitC s) (F.mulC s a r)) =
    if a = r then k.one else k.zero) ∧
  -- Coassociativity: `(Δ ⊗ id) ∘ Δ = (id ⊗ Δ) ∘ Δ`
  (∀ r a b c,
    fieldFinSum k (fun s : Fin 2 => k.mul (F.comulC r s c) (F.comulC s a b)) =
    fieldFinSum k (fun s : Fin 2 => k.mul (F.comulC r a s) (F.comulC s b c))) ∧
  -- Cocommutativity: `τ ∘ Δ = Δ`
  (∀ r a b, F.comulC r a b = F.comulC r b a) ∧
  -- Counitality: `(ε ⊗ id) ∘ Δ = id`
  (∀ r b,
    fieldFinSum k (fun a : Fin 2 => k.mul (F.counitC a) (F.comulC r a b)) =
    if r = b then k.one else k.zero) ∧
  -- Frobenius relation: `(m ⊗ id) ∘ (id ⊗ Δ) = Δ ∘ m = (id ⊗ m) ∘ (Δ ⊗ id)`
  (∀ a b c d,
    fieldFinSum k (fun s : Fin 2 => k.mul (F.comulC b s d) (F.mulC a s c)) =
    fieldFinSum k (fun s : Fin 2 => k.mul (F.mulC a b s) (F.comulC s c d)) ∧
    fieldFinSum k (fun s : Fin 2 => k.mul (F.comulC a c s) (F.mulC s b d)) =
    fieldFinSum k (fun s : Fin 2 => k.mul (F.mulC a b s) (F.comulC s c d)))

/-- An isomorphism between two 2D Frobenius algebras over `k`, given by a `2 × 2`
invertible matrix `mat` (`mat r a` = coefficient of `e_r` in `φ(e_a)`) intertwining
multiplication, comultiplication, unit, and counit. -/
structure FrobIso (k : FieldCharNe3) (F1 F2 : FrobAlg2 k) where
  mat : Fin 2 → Fin 2 → k.Carrier
  invMat : Fin 2 → Fin 2 → k.Carrier
  left_inv : ∀ a c,
    fieldFinSum k (fun b : Fin 2 => k.mul (invMat a b) (mat b c)) =
    if a = c then k.one else k.zero
  right_inv : ∀ a c,
    fieldFinSum k (fun b : Fin 2 => k.mul (mat a b) (invMat b c)) =
    if a = c then k.one else k.zero
  map_mul : ∀ a b s,
    fieldFinSum k (fun r : Fin 2 => k.mul (mat s r) (F1.mulC a b r)) =
    fieldFinSum k (fun a' : Fin 2 =>
      fieldFinSum k (fun b' : Fin 2 =>
        k.mul (F2.mulC a' b' s) (k.mul (mat a' a) (mat b' b))))
  map_comul : ∀ r a b,
    fieldFinSum k (fun a' : Fin 2 =>
      fieldFinSum k (fun b' : Fin 2 =>
        k.mul (k.mul (mat a a') (mat b b')) (F1.comulC r a' b'))) =
    fieldFinSum k (fun r' : Fin 2 => k.mul (F2.comulC r' a b) (mat r' r))
  map_unit : ∀ s,
    fieldFinSum k (fun r : Fin 2 => k.mul (mat s r) (F1.unitC r)) = F2.unitC s
  map_counit : ∀ r,
    fieldFinSum k (fun s : Fin 2 => k.mul (F2.counitC s) (mat s r)) = F1.counitC r

/-- The `sl_2` Khovanov-Rozansky Frobenius algebra `A_KR`:
`m(1,1)=1, m(1,x)=m(x,1)=x, m(x,x)=0`,
`Δ(1)=3(x⊗1 + 1⊗x), Δ(x)=3(x⊗x)`,
`η = 1`, `ε(1) = 0, ε(x) = 3⁻¹`. -/
def krFrobAlg (k : FieldCharNe3) : FrobAlg2 k where
  mulC a b r :=
    if a.val + b.val = r.val then k.one else k.zero
  comulC r a b :=
    if a.val + b.val = r.val + 1 then fieldThree k else k.zero
  unitC r :=
    if r.val = 0 then k.one else k.zero
  counitC r :=
    if r.val = 1 then k.inv (fieldThree k) else k.zero

/-- Khovanov's original enhanced-states Frobenius algebra `A_Kh = k[x]/(x^2)`:
`m(1,1)=1, m(1,x)=m(x,1)=x, m(x,x)=0`,
`Δ(1)=x⊗1 + 1⊗x, Δ(x)=x⊗x`,
`η = 1`, `ε(1) = 0, ε(x) = 1`. -/
def khFrobAlg (k : FieldCharNe3) : FrobAlg2 k where
  mulC a b r :=
    if a.val + b.val = r.val then k.one else k.zero
  comulC r a b :=
    if a.val + b.val = r.val + 1 then k.one else k.zero
  unitC r :=
    if r.val = 0 then k.one else k.zero
  counitC r :=
    if r.val = 1 then k.one else k.zero

/-- Action of multiplication of `F` on `k^4 → k^2`. -/
def frobMulVec (k : FieldCharNe3) (F : FrobAlg2 k) (v : Fin 2 × Fin 2 → k.Carrier) :
    Fin 2 → k.Carrier :=
  fun r =>
    fieldFinSum k (fun a : Fin 2 =>
      fieldFinSum k (fun b : Fin 2 => k.mul (F.mulC a b r) (v (a, b))))

/-- Action of comultiplication of `F` on `k^2 → k^4`. -/
def frobComulVec (k : FieldCharNe3) (F : FrobAlg2 k) (v : Fin 2 → k.Carrier) :
    Fin 2 × Fin 2 → k.Carrier :=
  fun idx =>
    fieldFinSum k (fun r : Fin 2 => k.mul (F.comulC r idx.1 idx.2) (v r))

/-! ## Section 4: Link Resolution Cubes, Enhanced-State Chain Complexes, and Cube Isomorphism -/

/-- Combinatorial merge of two distinct circles `i1 ≠ i2` among `c1` circles into circle `j`
among `c2` circles, with a bijection on all remaining circles. -/
structure MergeData (c1 c2 : Nat) where
  i1 : Fin c1
  i2 : Fin c1
  hneq : i1 ≠ i2
  j : Fin c2
  proj : Fin c1 → Fin c2
  other : Fin c2 → Fin c1
  proj_i1 : proj i1 = j
  proj_i2 : proj i2 = j
  proj_other : ∀ y, y ≠ j → proj (other y) = y
  other_ne_i1 : ∀ y, y ≠ j → other y ≠ i1
  other_ne_i2 : ∀ y, y ≠ j → other y ≠ i2
  other_proj : ∀ x, x ≠ i1 → x ≠ i2 → proj x ≠ j ∧ other (proj x) = x

/-- An elementary saddle cobordism along an edge of a link resolution cube:
either a merge (`c1 → c2`) or a split (`c1 → c2`, dual to a merge `c2 → c1`). -/
inductive EdgeCobordism (c1 c2 : Nat) where
  | merge : MergeData c1 c2 → EdgeCobordism c1 c2
  | split : MergeData c2 c1 → EdgeCobordism c1 c2

/-- Flip bit `i` of a smoothing vertex `v : Fin N → Bool`. -/
def toggleBit {N : Nat} (v : Fin N → Bool) (i : Fin N) : Fin N → Bool :=
  fun j => if j = i then !(v i) else v j

/-- Hamming weight `#{j : Fin N | v j = true}` of a smoothing vertex. -/
def hammingWeightAux : {N : Nat} → (Fin N → Bool) → Nat
  | 0, _ => 0
  | n + 1, v =>
    hammingWeightAux (fun i : Fin n => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
    (if v ⟨n, Nat.lt_succ_self n⟩ then 1 else 0)

/-- Number of `1`-bits strictly before position `i` in `v` (for the Koszul sign). -/
def countTrueBefore {N : Nat} (v : Fin N → Bool) (i : Fin N) : Nat :=
  hammingWeightAux (fun j : Fin i.val => v ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩)

/-- Koszul sign `(-1)^{#{j < i | v j = true}}` in `k`. -/
def koszulSign (k : FieldCharNe3) {N : Nat} (v : Fin N → Bool) (i : Fin N) : k.Carrier :=
  if countTrueBefore v i % 2 = 0 then k.one else k.neg k.one

/-- A link resolution cube with `N` crossings, circle count at each smoothing `v`,
and an elementary merge or split cobordism along every edge `v → toggleBit v i`
where `v i = false`. -/
structure LinkCube where
  N : Nat
  circles : (Fin N → Bool) → Nat
  edge : (v : Fin N → Bool) → (i : Fin N) → v i = false →
    EdgeCobordism (circles v) (circles (toggleBit v i))

/-- Enhanced-state vector space `A^{⊗ c}` on `c` circles: functions assigning a scalar
to every enhanced state `s : Fin c → Fin 2`. -/
def StateSpace (k : FieldCharNe3) (c : Nat) : Type :=
  (Fin c → Fin 2) → k.Carrier

/-- Lift a target state `t : Fin c2 → Fin 2` along a merge `e` with colors `a, b` on `i1, i2`. -/
def mergeLift {c1 c2 : Nat} (e : MergeData c1 c2) (t : Fin c2 → Fin 2)
    (a b : Fin 2) : Fin c1 → Fin 2 :=
  fun x => if x = e.i1 then a else if x = e.i2 then b else t (e.proj x)

/-- Action of a merge cobordism on enhanced states under Frobenius algebra `F`. -/
def mergeMap (k : FieldCharNe3) (F : FrobAlg2 k) {c1 c2 : Nat}
    (e : MergeData c1 c2) (α : StateSpace k c1) : StateSpace k c2 :=
  fun t =>
    fieldFinSum k (fun a : Fin 2 =>
      fieldFinSum k (fun b : Fin 2 =>
        k.mul (F.mulC a b (t e.j)) (α (mergeLift e t a b))))

/-- Lift a target state `t : Fin c2 → Fin 2` along a split `e : MergeData c2 c1`
with color `a` on the split circle `e.j`. -/
def splitLift {c1 c2 : Nat} (e : MergeData c2 c1) (t : Fin c2 → Fin 2)
    (a : Fin 2) : Fin c1 → Fin 2 :=
  fun y => if y = e.j then a else t (e.other y)

/-- Action of a split cobordism on enhanced states under Frobenius algebra `F`. -/
def splitMap (k : FieldCharNe3) (F : FrobAlg2 k) {c1 c2 : Nat}
    (e : MergeData c2 c1) (α : StateSpace k c1) : StateSpace k c2 :=
  fun t =>
    fieldFinSum k (fun a : Fin 2 =>
      k.mul (F.comulC a (t e.i1) (t e.i2)) (α (splitLift e t a)))

/-- Action of an edge cobordism on enhanced states under Frobenius algebra `F`. -/
def edgeMap (k : FieldCharNe3) (F : FrobAlg2 k) {c1 c2 : Nat} :
    EdgeCobordism c1 c2 → StateSpace k c1 → StateSpace k c2
  | .merge e => mergeMap k F e
  | .split e => splitMap k F e

/-- Degree-`r` cochain space of the cube complex associated to `D`: assigns an enhanced-state
vector in `A^{⊗ c(v)}` to every smoothing `v` of Hamming weight `r`. -/
def CubeCochain (k : FieldCharNe3) (D : LinkCube) (r : Nat) : Type :=
  (v : Fin D.N → Bool) → hammingWeightAux v = r → StateSpace k (D.circles v)

/-- Addition of cube cochains. -/
def cubeCochainAdd (k : FieldCharNe3) (D : LinkCube) (r : Nat)
    (α β : CubeCochain k D r) : CubeCochain k D r :=
  fun v hv s => k.add (α v hv s) (β v hv s)

/-- Zero cube cochain. -/
def cubeCochainZero (k : FieldCharNe3) (D : LinkCube) (r : Nat) : CubeCochain k D r :=
  fun _ _ _ => k.zero

/-- Negation of a cube cochain. -/
def cubeCochainNeg (k : FieldCharNe3) (D : LinkCube) (r : Nat)
    (α : CubeCochain k D r) : CubeCochain k D r :=
  fun v hv s => k.neg (α v hv s)

/-- The cube differential `d^r : C^r(D; F) → C^{r+1}(D; F)` with Koszul signs. -/
def cubeDiff (k : FieldCharNe3) (F : FrobAlg2 k) (D : LinkCube) (r : Nat)
    (α : CubeCochain k D r) : CubeCochain k D (r + 1) :=
  fun w hw s =>
    fieldFinSum k (fun i : Fin D.N =>
      if hi : w i = true then
        have hvFalse : toggleBit w i i = false := by simp [toggleBit, hi]
        have hvw : toggleBit (toggleBit w i) i = w := by
          funext j
          by_cases h : j = i
          · subst h; simp [toggleBit]
          · simp [toggleBit, h]
        have hwt : hammingWeightAux (toggleBit w i) = r := by
          have htw : ∀ {N : Nat} (u : Fin N → Bool) (idx : Fin N), u idx = true →
              hammingWeightAux (toggleBit u idx) + 1 = hammingWeightAux u := by
            intro N
            induction N with
            | zero => intro _ idx _; exact Fin.elim0 idx
            | succ n ih =>
              intro u idx hidx
              cases idx with
              | mk m hm =>
                change hammingWeightAux (fun j : Fin n => toggleBit u ⟨m, hm⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) +
                       (if toggleBit u ⟨m, hm⟩ ⟨n, Nat.lt_succ_self n⟩ then 1 else 0) + 1 =
                       hammingWeightAux (fun j : Fin n => u ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) +
                       (if u ⟨n, Nat.lt_succ_self n⟩ then 1 else 0)
                by_cases hlast : m = n
                · subst hlast
                  have hsub : (fun j : Fin m => toggleBit u ⟨m, hm⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) =
                              (fun j : Fin m => u ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) := by
                    funext j
                    have hne : (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (m + 1)) ≠ ⟨m, hm⟩ := by
                      intro heq; exact Nat.ne_of_lt j.isLt (congrArg Fin.val heq)
                    simp [toggleBit, hne]
                  rw [hsub]
                  have hself : toggleBit u ⟨m, hm⟩ ⟨m, Nat.lt_succ_self m⟩ = false := by
                    simp [toggleBit, hidx]
                  have hi' : u ⟨m, Nat.lt_succ_self m⟩ = true := hidx
                  rw [hself, hi']
                  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
                · have hlt : m < n := by omega
                  have hsub : (fun j : Fin n => toggleBit u ⟨m, hm⟩ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) =
                              toggleBit (fun j : Fin n => u ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) ⟨m, hlt⟩ := by
                    funext j
                    by_cases hj : j.val = m
                    · have h1 : (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (n + 1)) = ⟨m, hm⟩ := Fin.ext hj
                      have h2 : j = ⟨m, hlt⟩ := Fin.ext hj
                      simp [toggleBit, h2]
                    · have h1 : (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (n + 1)) ≠ ⟨m, hm⟩ := by
                        intro heq; exact hj (congrArg Fin.val heq)
                      have h2 : j ≠ ⟨m, hlt⟩ := by
                        intro heq; exact hj (congrArg Fin.val heq)
                      simp [toggleBit, h1, h2]
                  have hlastNe : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ ⟨m, hm⟩ := by
                    intro heq; exact hlast (congrArg Fin.val heq).symm
                  have hlastEq : toggleBit u ⟨m, hm⟩ ⟨n, Nat.lt_succ_self n⟩ = u ⟨n, Nat.lt_succ_self n⟩ := by
                    simp [toggleBit, hlastNe]
                  rw [hsub, hlastEq]
                  have hih := ih (fun j : Fin n => u ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) ⟨m, hlt⟩ hidx
                  omega
          have h1 := htw w i hi
          omega
        let edgeW : EdgeCobordism (D.circles (toggleBit w i)) (D.circles w) :=
          Eq.mp (congrArg (fun u => EdgeCobordism (D.circles (toggleBit w i)) (D.circles u)) hvw) (D.edge (toggleBit w i) i hvFalse)
        k.mul (koszulSign k w i) (edgeMap k F edgeW (α (toggleBit w i) hwt) s)
      else
        k.zero)

/-- Apply a `2 × 2` matrix `M` to tensor factor `idx : Fin c` of `StateSpace k c`. -/
def applyFactor (k : FieldCharNe3) {c : Nat} (M : Fin 2 → Fin 2 → k.Carrier)
    (idx : Fin c) (α : StateSpace k c) : StateSpace k c :=
  fun t =>
    fieldFinSum k (fun a : Fin 2 =>
      k.mul (M (t idx) a) (α (fun x => if x = idx then a else t x)))

/-- Apply `M` to tensor factors `0, 1, ..., m - 1` of `StateSpace k c` (`m ≤ c`). -/
def tensorPowerPrefix (k : FieldCharNe3) {c : Nat} (M : Fin 2 → Fin 2 → k.Carrier) :
    (m : Nat) → m ≤ c → StateSpace k c → StateSpace k c
  | 0, _, α => α
  | m + 1, hm, α =>
    applyFactor k M ⟨m, hm⟩ (tensorPowerPrefix k M m (Nat.le_of_lt hm) α)

/-- Full tensor power `M^{⊗ c} : StateSpace k c → StateSpace k c`. -/
def tensorPower (k : FieldCharNe3) (c : Nat) (M : Fin 2 → Fin 2 → k.Carrier) :
    StateSpace k c → StateSpace k c :=
  tensorPowerPrefix k M c (Nat.le_refl c)

/-- Induced map on degree-`r` cube cochains from a `2 × 2` matrix `M`. -/
def cubeTensorMap (k : FieldCharNe3) (D : LinkCube) (M : Fin 2 → Fin 2 → k.Carrier)
    (r : Nat) (α : CubeCochain k D r) : CubeCochain k D r :=
  fun v hv => tensorPower k (D.circles v) M (α v hv)

/-! ## Section 5: Concrete Instantiation — `𝔽_5`, Unknot Cube, and Hopf Link Cube -/

/-- The finite field `𝔽_5` (`char = 5 ≠ 3`, with `3⁻¹ = 2`). -/
def F5Field : FieldCharNe3 where
  Carrier := Fin 5
  decEq := inferInstance
  zero := ⟨0, by decide⟩
  one := ⟨1, by decide⟩
  add a b := ⟨(a.val + b.val) % 5, Nat.mod_lt _ (by decide)⟩
  neg a := ⟨(5 - a.val) % 5, Nat.mod_lt _ (by decide)⟩
  mul a b := ⟨(a.val * b.val) % 5, Nat.mod_lt _ (by decide)⟩
  inv a :=
    match a.val with
    | 1 => ⟨1, by decide⟩
    | 2 => ⟨3, by decide⟩
    | 3 => ⟨2, by decide⟩
    | 4 => ⟨4, by decide⟩
    | _ => ⟨0, by decide⟩
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_left_neg := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  zero_ne_one := by decide
  mul_inv_cancel := by decide
  inv_zero := by decide
  three_ne_zero := by decide

/-- Merge data for merging two circles `0, 1` into one circle `0`. -/
def merge2to1 : MergeData 2 1 where
  i1 := ⟨0, by decide⟩
  i2 := ⟨1, by decide⟩
  hneq := by decide
  j := ⟨0, by decide⟩
  proj _ := ⟨0, by decide⟩
  other _ := ⟨0, by decide⟩
  proj_i1 := rfl
  proj_i2 := rfl
  proj_other := by decide
  other_ne_i1 := by decide
  other_ne_i2 := by decide
  other_proj := by decide

/-- The 0-crossing unknot resolution cube (single smoothing with 1 circle). -/
def unknotCube : LinkCube where
  N := 0
  circles _ := 1
  edge _ i _ := Fin.elim0 i

/-- The 2-crossing Hopf link resolution cube:
`(0,0) ↦ 2`, `(1,0) ↦ 1`, `(0,1) ↦ 1`, `(1,1) ↦ 2`,
with merges on edges `0 → 1` and splits on edges `1 → 2`. -/
def hopfCube : LinkCube where
  N := 2
  circles v :=
    if v 0 = v 1 then 2 else 1
  edge v i hi := by
    cases h0 : v 0 <;> cases h1 : v 1
    · have hc2 : (if toggleBit v i 0 = toggleBit v i 1 then 2 else 1) = 1 := by
        match i with
        | ⟨0, _⟩ => simp [toggleBit, h0, h1]
        | ⟨1, _⟩ => simp [toggleBit, h0, h1]
      exact Eq.mp (by rw [hc2]; rfl) (EdgeCobordism.merge merge2to1)
    · have hc2 : (if toggleBit v i 0 = toggleBit v i 1 then 2 else 1) = 2 := by
        match i with
        | ⟨0, _⟩ => simp [toggleBit, h0, h1]
        | ⟨1, _⟩ => change v 1 = false at hi; rw [h1] at hi; cases hi
      exact Eq.mp (by rw [hc2]; rfl) (EdgeCobordism.split merge2to1)
    · have hc2 : (if toggleBit v i 0 = toggleBit v i 1 then 2 else 1) = 2 := by
        match i with
        | ⟨0, _⟩ => change v 0 = false at hi; rw [h0] at hi; cases hi
        | ⟨1, _⟩ => simp [toggleBit, h0, h1]
      exact Eq.mp (by rw [hc2]; rfl) (EdgeCobordism.split merge2to1)
    · exfalso
      match i with
      | ⟨0, _⟩ => change v 0 = false at hi; rw [h0] at hi; cases hi
      | ⟨1, _⟩ => change v 1 = false at hi; rw [h1] at hi; cases hi

/-- Equivalence relation for degree-`r` homology of a cube complex (`r ≥ 1`):
`α ~ β` iff `α - β ∈ im d^{r-1}`. -/
def cubeHomRel (k : FieldCharNe3) (F : FrobAlg2 k) (D : LinkCube) (r : Nat)
    (α β : { x : CubeCochain k D (r + 1) // cubeDiff k F D (r + 1) x = cubeCochainZero k D (r + 2) }) :
    Prop :=
  ∃ γ : CubeCochain k D r,
    cubeCochainAdd k D (r + 1) α.val (cubeCochainNeg k D (r + 1) β.val) = cubeDiff k F D r γ

/-- Degree-0 homology `H^0(D; F) = ker d^0`. -/
def CubeH0 (k : FieldCharNe3) (F : FrobAlg2 k) (D : LinkCube) : Type :=
  { x : CubeCochain k D 0 // cubeDiff k F D 0 x = cubeCochainZero k D 1 }

/-- Degree-`(r + 1)` homology `H^{r+1}(D; F) = ker d^{r+1} / im d^r`. -/
def CubeHSucc (k : FieldCharNe3) (F : FrobAlg2 k) (D : LinkCube) (r : Nat) : Type :=
  Quot (cubeHomRel k F D r)

/-! ## Section 6: Main Theorem -/

/--
**Main Theorem (mo-92307)**: Over any field `k` of characteristic `≠ 3`, the `sl_2`
Khovanov-Rozansky matrix factorization homology and Khovanov's original enhanced-states
link homology are canonically isomorphic at the level of Frobenius algebras, chain
complexes, and homology:

1. **Matrix Factorization Homology of the `sl_2` Unknot and Two-Circle Link**:
   - `krUnknotH0ToVec k : H^0(M_○) → k^2` is a bijection (`H^0(M_○) ≅ k^2`), and
     `H^1(M_○)` is trivial (all elements equal).
   - `krTwoCircleH0ToVec k : H^0(M_○○) → k^4` is a bijection (`H^0(M_○○) ≅ k^4`),
     and `H^1(M_○○)` is trivial.
2. **KR Saddle Cobordisms Induce `A_KR` and `A_KR ≃ A_Kh`**:
   - The diagonal merge `poly2Diag` on `M_○○ → M_○` and the difference-quotient split
     `poly1KRSplit` on `M_○ → M_○○` induce `frobMulVec k (krFrobAlg k)` and
     `frobComulVec k (krFrobAlg k)` under `krUnknotH0ToVec` and `krTwoCircleH0ToVec`.
   - Both `krFrobAlg k` and `khFrobAlg k` satisfy all commutative Frobenius algebra
     axioms (`IsCommFrobAlg2`), and there exists a strict Frobenius algebra isomorphism
     `FrobIso k (krFrobAlg k) (khFrobAlg k)`.
3. **Chain-Level Cube Isomorphism for Arbitrary Link Resolution Cubes**:
   - For every link resolution cube `D` and every Frobenius algebra isomorphism
     `φ : FrobIso k F1 F2`, the tensor-power map `cubeTensorMap k D φ.mat` is a
     bijective chain-complex isomorphism between the `F1`-cube and `F2`-cube
     (commuting with `cubeDiff`, with two-sided inverse `cubeTensorMap k D φ.invMat`).
   - In particular, for every link resolution cube `D`, the `sl_2` KR cube complex and
     the original Khovanov enhanced-states cube complex are isomorphic as chain complexes.
4. **Concrete Non-Degenerate Instantiation over `𝔽_5`**:
   - On `unknotCube`: `CubeH0 F5Field (krFrobAlg F5Field) unknotCube` and
     `CubeH0 F5Field (khFrobAlg F5Field) unknotCube` are both in bijection with `Fin 2 → Fin 5`.
   - On `hopfCube`: `d^1 ∘ d^0 = 0` for both `krFrobAlg F5Field` and `khFrobAlg F5Field`,
     and for both theories `H^0` is in bijection with `Fin 2 → Fin 5` (`dim = 2`),
     `H^1` is trivial (`dim = 0`), and `H^2` is in bijection with `Fin 2 → Fin 5` (`dim = 2`).
-/
theorem main :
    -- Part 1: Matrix factorization homology of the sl_2 unknot and two-circle link
    (∀ k : FieldCharNe3,
      (∃ inv1 : (Fin 2 → k.Carrier) → MFH0 (krUnknotMF k),
        (∀ x, inv1 (krUnknotH0ToVec k x) = x) ∧
        (∀ v, krUnknotH0ToVec k (inv1 v) = v)) ∧
      (∀ x y : MFH1 (krUnknotMF k), x = y) ∧
      (∃ inv2 : (Fin 2 × Fin 2 → k.Carrier) → MFH0 (krTwoCircleMF k),
        (∀ x, inv2 (krTwoCircleH0ToVec k x) = x) ∧
        (∀ v, krTwoCircleH0ToVec k (inv2 v) = v)) ∧
      (∀ x y : MFH1 (krTwoCircleMF k), x = y)) ∧
    -- Part 2: KR saddle cobordisms induce krFrobAlg, and krFrobAlg ≃ khFrobAlg
    (∀ k : FieldCharNe3,
      (∀ p : Poly2 k,
        (fun idx : Fin 2 => (poly2Diag k p).val idx.val) =
        frobMulVec k (krFrobAlg k) (fun idx : Fin 2 × Fin 2 => p.val idx.1.val idx.2.val)) ∧
      (∀ p : Poly1 k,
        (fun idx : Fin 2 × Fin 2 => (poly1KRSplit k p).val idx.1.val idx.2.val) =
        frobComulVec k (krFrobAlg k) (fun idx : Fin 2 => p.val idx.val)) ∧
      IsCommFrobAlg2 k (krFrobAlg k) ∧
      IsCommFrobAlg2 k (khFrobAlg k) ∧
      Nonempty (FrobIso k (krFrobAlg k) (khFrobAlg k))) ∧
    -- Part 3: Chain-level cube isomorphism for arbitrary link resolution cubes
    (∀ (k : FieldCharNe3) (F1 F2 : FrobAlg2 k) (φ : FrobIso k F1 F2) (D : LinkCube),
      (∀ r α, cubeTensorMap k D φ.invMat r (cubeTensorMap k D φ.mat r α) = α) ∧
      (∀ r β, cubeTensorMap k D φ.mat r (cubeTensorMap k D φ.invMat r β) = β) ∧
      (∀ r α,
        cubeTensorMap k D φ.mat (r + 1) (cubeDiff k F1 D r α) =
        cubeDiff k F2 D r (cubeTensorMap k D φ.mat r α))) ∧
    -- Part 4: Concrete non-degenerate instantiation (Unknot and Hopf link over F_5)
    ((∃ (f : CubeH0 F5Field (krFrobAlg F5Field) unknotCube → (Fin 2 → Fin 5))
        (g : (Fin 2 → Fin 5) → CubeH0 F5Field (krFrobAlg F5Field) unknotCube),
        (∀ x, g (f x) = x) ∧ (∀ v, f (g v) = v)) ∧
     (∃ (f : CubeH0 F5Field (khFrobAlg F5Field) unknotCube → (Fin 2 → Fin 5))
        (g : (Fin 2 → Fin 5) → CubeH0 F5Field (khFrobAlg F5Field) unknotCube),
        (∀ x, g (f x) = x) ∧ (∀ v, f (g v) = v)) ∧
     (∀ α : CubeCochain F5Field hopfCube 0,
        cubeDiff F5Field (krFrobAlg F5Field) hopfCube 1
          (cubeDiff F5Field (krFrobAlg F5Field) hopfCube 0 α) =
        cubeCochainZero F5Field hopfCube 2) ∧
     (∀ α : CubeCochain F5Field hopfCube 0,
        cubeDiff F5Field (khFrobAlg F5Field) hopfCube 1
          (cubeDiff F5Field (khFrobAlg F5Field) hopfCube 0 α) =
        cubeCochainZero F5Field hopfCube 2) ∧
     (∃ (f : CubeH0 F5Field (krFrobAlg F5Field) hopfCube → (Fin 2 → Fin 5))
        (g : (Fin 2 → Fin 5) → CubeH0 F5Field (krFrobAlg F5Field) hopfCube),
        (∀ x, g (f x) = x) ∧ (∀ v, f (g v) = v)) ∧
     (∀ x y : CubeHSucc F5Field (krFrobAlg F5Field) hopfCube 0, x = y) ∧
     (∃ (f : CubeHSucc F5Field (krFrobAlg F5Field) hopfCube 1 → (Fin 2 → Fin 5))
        (g : (Fin 2 → Fin 5) → CubeHSucc F5Field (krFrobAlg F5Field) hopfCube 1),
        (∀ x, g (f x) = x) ∧ (∀ v, f (g v) = v)) ∧
     (∃ (f : CubeH0 F5Field (khFrobAlg F5Field) hopfCube → (Fin 2 → Fin 5))
        (g : (Fin 2 → Fin 5) → CubeH0 F5Field (khFrobAlg F5Field) hopfCube),
        (∀ x, g (f x) = x) ∧ (∀ v, f (g v) = v)) ∧
     (∀ x y : CubeHSucc F5Field (khFrobAlg F5Field) hopfCube 0, x = y) ∧
     (∃ (f : CubeHSucc F5Field (khFrobAlg F5Field) hopfCube 1 → (Fin 2 → Fin 5))
        (g : (Fin 2 → Fin 5) → CubeHSucc F5Field (khFrobAlg F5Field) hopfCube 1),
        (∀ x, g (f x) = x) ∧ (∀ v, f (g v) = v))) := by
  sorry

end OMA.S_mo_92307
