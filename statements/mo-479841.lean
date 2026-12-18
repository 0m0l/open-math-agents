import Mathlib.Logic.Basic

namespace OMA.S_mo_479841

/-- A commutative ring equipped with a Frobenius ring endomorphism F. -/
structure FrobRing (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  F : K → K
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  neg_add_cancel : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  F_zero : F zero = zero
  F_one : F one = one
  F_add : ∀ a b, F (add a b) = add (F a) (F b)
  F_mul : ∀ a b, F (mul a b) = mul (F a) (F b)

/-- A 2x2 matrix over K. -/
structure SL2Mat (K : Type) where
  a : K
  b : K
  c : K
  d : K

/-- Subtraction in a Frobenius ring. -/
def frobSub {K : Type} (R : FrobRing K) (x y : K) : K :=
  R.add x (R.neg y)

/-- Identity 2x2 matrix over R. -/
def sl2MatOne {K : Type} (R : FrobRing K) : SL2Mat K :=
  ⟨R.one, R.zero, R.zero, R.one⟩

/-- Multiplication of 2x2 matrices over R. -/
def sl2MatMul {K : Type} (R : FrobRing K) (g h : SL2Mat K) : SL2Mat K :=
  ⟨R.add (R.mul g.a h.a) (R.mul g.b h.c),
   R.add (R.mul g.a h.b) (R.mul g.b h.d),
   R.add (R.mul g.c h.a) (R.mul g.d h.c),
   R.add (R.mul g.c h.b) (R.mul g.d h.d)⟩

/-- Adjugate inverse of a 2x2 matrix of determinant 1 over R. -/
def sl2MatInv {K : Type} (R : FrobRing K) (g : SL2Mat K) : SL2Mat K :=
  ⟨g.d, R.neg g.b, R.neg g.c, g.a⟩

/-- Membership in SL_2(K^F): all entries are F-fixed and ad - bc = 1. -/
def IsSL2Fixed {K : Type} (R : FrobRing K) (g : SL2Mat K) : Prop :=
  R.F g.a = g.a ∧ R.F g.b = g.b ∧ R.F g.c = g.c ∧ R.F g.d = g.d ∧
  frobSub R (R.mul g.a g.d) (R.mul g.b g.c) = R.one

/-- The non-split Coxeter torus T_s = {t in K | t * F(t) = 1}. -/
def IsCoxeterTorus {K : Type} (R : FrobRing K) (t : K) : Prop :=
  R.mul t (R.F t) = R.one

/-- The Deligne-Lusztig determinant F(x)*y - x*F(y) on K^2. -/
def dlDet {K : Type} (R : FrobRing K) (p : K × K) : K :=
  frobSub R (R.mul (R.F p.1) p.2) (R.mul p.1 (R.F p.2))

/-- The affine Drinfeld curve X_tilde(s) = {(x, y) in K^2 | F(x)*y - x*F(y) = 1}. -/
def OnDrinfeldCurve {K : Type} (R : FrobRing K) (p : K × K) : Prop :=
  dlDet R p = R.one

/-- Left action of SL_2(K^F) on K^2. -/
def sl2Act {K : Type} (R : FrobRing K) (g : SL2Mat K) (p : K × K) : K × K :=
  (R.add (R.mul g.a p.1) (R.mul g.b p.2), R.add (R.mul g.c p.1) (R.mul g.d p.2))

/-- Scalar action of the non-split Coxeter torus T_s on K^2. -/
def torusAct {K : Type} (R : FrobRing K) (t : K) (p : K × K) : K × K :=
  (R.mul t p.1, R.mul t p.2)

/-- Finite sum of an Int-valued function on Fin n. -/
def sumFin : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumFin (fun i : Fin n => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

/-- Bijectivity of a self-map on Fin n. -/
def IsBijection {n : Nat} (σ : Fin n → Fin n) : Prop :=
  (∀ i j, σ i = σ j → i = j) ∧ (∀ j, ∃ i, σ i = j)

/-- Trivial subrepresentation 1 = H_c^0(P^1) inside Fun(X(1), Z). -/
def IsConst {n : Nat} (f : Fin n → Int) : Prop :=
  ∀ i j, f i = f j

/-- Steinberg subrepresentation St = H_c^1(X(s)) inside Fun(X(1), Z). -/
def IsSteinberg {n : Nat} (f : Fin n → Int) : Prop :=
  sumFin f = 0

/-- A finite group of order N on Fin N. -/
structure FinGroup (N : Nat) where
  one : Fin N
  mul : Fin N → Fin N → Fin N
  inv : Fin N → Fin N
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul_cancel : ∀ a, mul (inv a) a = one
  mul_inv_cancel : ∀ a, mul a (inv a) = one

/-- Integer-scaled character inner product |G| * <chi, psi>_G = sum_{g in G} chi(g) psi(g^{-1}). -/
def innerZ {N : Nat} (G : FinGroup N) (χ ψ : Fin N → Int) : Int :=
  sumFin (fun g : Fin N => χ g * ψ (G.inv g))

/-- Orthonormality of a family of class functions with respect to innerZ. -/
def IsOrthonormal {N r : Nat} (G : FinGroup N) (irred : Fin r → Fin N → Int) : Prop :=
  ∀ a b : Fin r, innerZ G (irred a) (irred b) = if a = b then (N : Int) else 0

/-- Alternating sign (-1)^i for cohomological degree i. -/
def altSign (i : Nat) : Int :=
  if i % 2 = 0 then 1 else -1

/-- Character of the degree-i cohomology H_c^i from its irreducible multiplicities. -/
def degChar {N D r : Nat} (irred : Fin r → Fin N → Int)
    (mult : Fin (D + 1) → Fin r → Nat) (i : Fin (D + 1)) (g : Fin N) : Int :=
  sumFin (fun ρ : Fin r => (mult i ρ : Int) * irred ρ g)

/-- Lefschetz / Deligne-Lusztig alternating virtual character sum_i (-1)^i [H_c^i]. -/
def lefschetzChar {N D r : Nat} (irred : Fin r → Fin N → Int)
    (mult : Fin (D + 1) → Fin r → Nat) (g : Fin N) : Int :=
  sumFin (fun i : Fin (D + 1) => altSign i.val * degChar irred mult i g)

/-- The finite field F_4 = F_2[w] / (w^2 + w + 1). -/
inductive F4 where
  | z0 | z1 | w | w2
  deriving DecidableEq

/-- Addition in F_4 (characteristic 2). -/
def f4Add : F4 → F4 → F4
  | .z0, x => x
  | x, .z0 => x
  | .z1, .z1 => .z0
  | .z1, .w => .w2
  | .z1, .w2 => .w
  | .w, .z1 => .w2
  | .w, .w => .z0
  | .w, .w2 => .z1
  | .w2, .z1 => .w
  | .w2, .w => .z1
  | .w2, .w2 => .z0

/-- Multiplication in F_4. -/
def f4Mul : F4 → F4 → F4
  | .z0, _ => .z0
  | _, .z0 => .z0
  | .z1, x => x
  | x, .z1 => x
  | .w, .w => .w2
  | .w, .w2 => .z1
  | .w2, .w => .z1
  | .w2, .w2 => .w

/-- Frobenius automorphism F(x) = x^2 on F_4 fixing F_2 = {z0, z1}. -/
def f4Frob : F4 → F4
  | .z0 => .z0
  | .z1 => .z1
  | .w => .w2
  | .w2 => .w

/-- F_4 as a Frobenius ring with fixed subfield F_2. -/
def f4FrobRing : FrobRing F4 where
  zero := .z0
  one := .z1
  add := f4Add
  neg := id
  mul := f4Mul
  F := f4Frob
  add_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  add_comm := by intro a b; cases a <;> cases b <;> rfl
  zero_add := by intro a; cases a <;> rfl
  neg_add_cancel := by intro a; cases a <;> rfl
  mul_assoc := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  mul_comm := by intro a b; cases a <;> cases b <;> rfl
  one_mul := by intro a; cases a <;> rfl
  left_distrib := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  F_zero := rfl
  F_one := rfl
  F_add := by intro a b; cases a <;> cases b <;> rfl
  F_mul := by intro a b; cases a <;> cases b <;> rfl

/-- The 6 elements of SL_2(F_2) realized as 2x2 matrices over F_4^{Frob}. -/
def sl2F2Mat : Fin 6 → SL2Mat F4
  | ⟨0, _⟩ => ⟨.z1, .z0, .z0, .z1⟩
  | ⟨1, _⟩ => ⟨.z1, .z1, .z0, .z1⟩
  | ⟨2, _⟩ => ⟨.z1, .z0, .z1, .z1⟩
  | ⟨3, _⟩ => ⟨.z0, .z1, .z1, .z0⟩
  | ⟨4, _⟩ => ⟨.z0, .z1, .z1, .z1⟩
  | ⟨5, _⟩ => ⟨.z1, .z1, .z1, .z0⟩

/-- Index of a 2x2 matrix in SL_2(F_2). -/
def sl2F2Index (g : SL2Mat F4) : Fin 6 :=
  match g.a, g.b, g.c, g.d with
  | .z1, .z0, .z0, .z1 => ⟨0, by decide⟩
  | .z1, .z1, .z0, .z1 => ⟨1, by decide⟩
  | .z1, .z0, .z1, .z1 => ⟨2, by decide⟩
  | .z0, .z1, .z1, .z0 => ⟨3, by decide⟩
  | .z0, .z1, .z1, .z1 => ⟨4, by decide⟩
  | .z1, .z1, .z1, .z0 => ⟨5, by decide⟩
  | _, _, _, _ => ⟨0, by decide⟩

/-- The finite group SL_2(F_2) of order 6. -/
def sl2F2Group : FinGroup 6 where
  one := ⟨0, by decide⟩
  mul := fun i j => sl2F2Index (sl2MatMul f4FrobRing (sl2F2Mat i) (sl2F2Mat j))
  inv := fun i => sl2F2Index (sl2MatInv f4FrobRing (sl2F2Mat i))
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  inv_mul_cancel := by decide
  mul_inv_cancel := by decide

/-- Representatives of the 3 points of X(1) = P^1(F_2). -/
def p1F2Rep : Fin 3 → F4 × F4
  | ⟨0, _⟩ => (.z1, .z0)
  | ⟨1, _⟩ => (.z0, .z1)
  | ⟨2, _⟩ => (.z1, .z1)

/-- Action of SL_2(F_2) on X(1) = P^1(F_2). -/
def sl2F2ActP1 (g : Fin 6) (p : Fin 3) : Fin 3 :=
  match sl2Act f4FrobRing (sl2F2Mat g) (p1F2Rep p) with
  | (.z1, .z0) => ⟨0, by decide⟩
  | (.z0, .z1) => ⟨1, by decide⟩
  | _ => ⟨2, by decide⟩

/-- Permutation character of H_c^0(X(1)) for SL_2(F_2). -/
def sl2F2PermChar (g : Fin 6) : Int :=
  sumFin (fun p : Fin 3 => if sl2F2ActP1 g p = p then 1 else 0)

/-- The 3 irreducible characters of SL_2(F_2): trivial (0), Steinberg (1), cuspidal (2). -/
def sl2F2Irred : Fin 3 → Fin 6 → Int
  | ⟨0, _⟩, _ => 1
  | ⟨1, _⟩, g => sl2F2PermChar g - 1
  | ⟨2, _⟩, g => if sl2F2Group.mul g g = sl2F2Group.one ∧ g ≠ sl2F2Group.one then -1 else 1

/-- Cohomology multiplicities of X(1) = P^1(F_2): H_c^0 = 1 + St. -/
def multX1 : Fin 3 → Fin 3 → Nat
  | ⟨0, _⟩, ⟨0, _⟩ => 1
  | ⟨0, _⟩, ⟨1, _⟩ => 1
  | _, _ => 0

/-- Cohomology multiplicities of X(s) (trivial torus character): H_c^1 = St, H_c^2 = 1. -/
def multXsTriv : Fin 3 → Fin 3 → Nat
  | ⟨1, _⟩, ⟨1, _⟩ => 1
  | ⟨2, _⟩, ⟨0, _⟩ => 1
  | _, _ => 0

/-- Cohomology multiplicities of X_tilde(s)_theta (non-trivial torus character): H_c^1 = cusp. -/
def multXsCusp : Fin 3 → Fin 3 → Nat
  | ⟨1, _⟩, ⟨2, _⟩ => 1
  | _, _ => 0

/-- Decomposition of cohomology of Deligne-Lusztig varieties (MO 479841):
    1. First-principles Frobenius-ring geometry of SL_2(K^F), the non-split Coxeter torus T_s,
       and the Drinfeld curve X_tilde(s): commuting G x T_s action and free T_s-torsor fibers
       over X(s) = P^1(K) \ P^1(K^F).
    2. General G-module direct-sum decomposition H_c^0(X(1)) = 1 + St (excision on P^1).
    3. General finite-group Lefschetz character multiplicity extraction, degree-disjointness
       uniqueness, single-degree concentration/irreducibility criterion, and cancellation
       obstruction explaining when R_T^G(theta) determines individual degrees H_c^i.
    4. Complete concrete instantiation on SL_2(F_2) and X_tilde(s)(F_4): exact cardinalities
       |SL_2(F_2)| = 6, |X_tilde(s)(F_4)| = 6, |T_s| = 3, orthonormality and Burnside
       completeness of {1, St, cusp}, Deligne-Lusztig orthogonality of R_{T_1}^G(1),
       R_{T_s}^G(1), and R_{T_s}^G(theta), and exhaustion of all irreducibles by degree. -/
theorem main :
    (∀ (K : Type) (R : FrobRing K),
      IsSL2Fixed R (sl2MatOne R) ∧
      (∀ g h, IsSL2Fixed R g → IsSL2Fixed R h → IsSL2Fixed R (sl2MatMul R g h)) ∧
      (∀ g, IsSL2Fixed R g → IsSL2Fixed R (sl2MatInv R g)) ∧
      (∀ g p, IsSL2Fixed R g → dlDet R (sl2Act R g p) = dlDet R p) ∧
      (IsCoxeterTorus R R.one ∧
       ∀ t₁ t₂, IsCoxeterTorus R t₁ → IsCoxeterTorus R t₂ → IsCoxeterTorus R (R.mul t₁ t₂)) ∧
      (∀ t p, IsCoxeterTorus R t → OnDrinfeldCurve R p → OnDrinfeldCurve R (torusAct R t p)) ∧
      (∀ g t p, sl2Act R g (torusAct R t p) = torusAct R t (sl2Act R g p)) ∧
      (∀ p q, OnDrinfeldCurve R p → OnDrinfeldCurve R q →
        (R.mul p.1 q.2 = R.mul p.2 q.1 ↔
          ∃ t, IsCoxeterTorus R t ∧ torusAct R t p = q ∧
            ∀ t', torusAct R t' p = q → t' = t))) ∧
    (∀ (q : Nat) (σ : Fin (q + 1) → Fin (q + 1)), IsBijection σ →
      (∀ f : Fin (q + 1) → Int, IsConst f → IsConst (fun i => f (σ i))) ∧
      (∀ f : Fin (q + 1) → Int, IsSteinberg f → IsSteinberg (fun i => f (σ i))) ∧
      (∀ f : Fin (q + 1) → Int, IsConst f → IsSteinberg f → ∀ i, f i = 0) ∧
      (∀ f : Fin (q + 1) → Int,
        ∃ f₁ fSt : Fin (q + 1) → Int,
          IsConst f₁ ∧ IsSteinberg fSt ∧
          (∀ i, ((q + 1 : Nat) : Int) * f i = f₁ i + fSt i) ∧
          (∀ g₁ gSt : Fin (q + 1) → Int,
            IsConst g₁ → IsSteinberg gSt →
            (∀ i, ((q + 1 : Nat) : Int) * f i = g₁ i + gSt i) →
            (∀ i, g₁ i = f₁ i) ∧ (∀ i, gSt i = fSt i)) ∧
          (∀ h₁ hSt : Fin (q + 1) → Int,
            IsConst h₁ → IsSteinberg hSt →
            (∀ i, ((q + 1 : Nat) : Int) * f (σ i) = h₁ i + hSt i) →
            (∀ i, h₁ i = f₁ (σ i)) ∧ (∀ i, hSt i = fSt (σ i))))) ∧
    (∀ (N D r : Nat) (G : FinGroup N) (irred : Fin r → Fin N → Int),
      0 < N → IsOrthonormal G irred →
      (∀ (mult : Fin (D + 1) → Fin r → Nat) (ρ : Fin r),
        innerZ G (lefschetzChar irred mult) (irred ρ) =
          (N : Int) * sumFin (fun i : Fin (D + 1) => altSign i.val * (mult i ρ : Int))) ∧
      (∀ (mult : Fin (D + 1) → Fin r → Nat),
        (∀ ρ i j, 0 < mult i ρ → 0 < mult j ρ → i = j) →
        (∀ ρ i, 0 < mult i ρ →
          innerZ G (lefschetzChar irred mult) (irred ρ) =
            altSign i.val * (N : Int) * (mult i ρ : Int) ∧
          innerZ G (lefschetzChar irred mult) (irred ρ) ≠ 0) ∧
        (∀ ρ, (∀ i, mult i ρ = 0) →
          innerZ G (lefschetzChar irred mult) (irred ρ) = 0)) ∧
      (∀ (mult : Fin (D + 1) → Fin r → Nat) (d : Fin (D + 1)),
        (∀ i, i ≠ d → ∀ ρ, mult i ρ = 0) →
        (∀ ρ, altSign d.val * innerZ G (lefschetzChar irred mult) (irred ρ) =
            (N : Int) * (mult d ρ : Int)) ∧
        innerZ G (lefschetzChar irred mult) (lefschetzChar irred mult) =
          (N : Int) * sumFin (fun ρ : Fin r => (mult d ρ : Int) * (mult d ρ : Int)) ∧
        (innerZ G (lefschetzChar irred mult) (lefschetzChar irred mult) = (N : Int) ↔
          ∃ ρ, mult d ρ = 1 ∧ ∀ ρ', ρ' ≠ ρ → mult d ρ' = 0)) ∧
      (1 ≤ D → 1 ≤ r →
        ∃ m₁ m₂ : Fin (D + 1) → Fin r → Nat,
          m₁ ≠ m₂ ∧ ∀ g, lefschetzChar irred m₁ g = lefschetzChar irred m₂ g)) ∧
    ((∀ i : Fin 6, IsSL2Fixed f4FrobRing (sl2F2Mat i)) ∧
      (∀ g : SL2Mat F4, IsSL2Fixed f4FrobRing g →
        ∃ i : Fin 6, sl2F2Mat i = g ∧ ∀ j : Fin 6, sl2F2Mat j = g → j = i) ∧
      (∀ i j : Fin 6, sl2F2Mat (sl2F2Group.mul i j) = sl2MatMul f4FrobRing (sl2F2Mat i) (sl2F2Mat j)) ∧
      (∃ pts : Fin 6 → F4 × F4,
        (∀ i j, pts i = pts j → i = j) ∧
        (∀ i, OnDrinfeldCurve f4FrobRing (pts i)) ∧
        (∀ p, OnDrinfeldCurve f4FrobRing p → ∃ i, pts i = p)) ∧
      (∀ t : F4, IsCoxeterTorus f4FrobRing t ↔ (t = .z1 ∨ t = .w ∨ t = .w2)) ∧
      IsOrthonormal sl2F2Group sl2F2Irred ∧
      sumFin (fun ρ : Fin 3 => sl2F2Irred ρ sl2F2Group.one * sl2F2Irred ρ sl2F2Group.one) = 6 ∧
      (∀ g : Fin 6, degChar sl2F2Irred multX1 ⟨0, by decide⟩ g = sl2F2PermChar g) ∧
      innerZ sl2F2Group (lefschetzChar sl2F2Irred multX1) (lefschetzChar sl2F2Irred multX1) = 12 ∧
      innerZ sl2F2Group (lefschetzChar sl2F2Irred multXsTriv) (lefschetzChar sl2F2Irred multXsTriv) = 12 ∧
      innerZ sl2F2Group (lefschetzChar sl2F2Irred multX1) (lefschetzChar sl2F2Irred multXsTriv) = 0 ∧
      innerZ sl2F2Group (lefschetzChar sl2F2Irred multXsCusp) (lefschetzChar sl2F2Irred multXsCusp) = 6 ∧
      innerZ sl2F2Group (lefschetzChar sl2F2Irred multXsCusp) (lefschetzChar sl2F2Irred multX1) = 0 ∧
      innerZ sl2F2Group (lefschetzChar sl2F2Irred multXsCusp) (lefschetzChar sl2F2Irred multXsTriv) = 0 ∧
      (∀ ρ : Fin 3, ∃ i : Fin 3, 0 < multX1 i ρ ∨ 0 < multXsTriv i ρ ∨ 0 < multXsCusp i ρ)) := by
  sorry

end OMA.S_mo_479841
