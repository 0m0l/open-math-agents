import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_504364

/-!
# MathOverflow 504364: A character isometry in A_5

This formalization captures the core question and its resolution via Green
correspondence and Broue perfect isometries:
1. Exact character-table framework over Z[phi] (phi^2 = phi + 1) for
   G = A_5, H_3 = N_{A_5}(C_3) = S_3 (strongly 3-embedded), and
   H_5 = N_{A_5}(C_5) = D_{10} (strongly 5-embedded), including orthogonality
   and Frobenius reciprocity.
2. General Green-correspondence character shadow theorem: over any finite
   class-function space with positive class sizes, if an isometry differs from
   induction on cf(H)^0 by a function vanishing on p-singular classes, then it
   automatically extends induction on cf(H)^0.
3. Positive witness (G = A_5, p = 3, H = S_3): existence of a Z[phi]-linear
   isometry g on virtual characters R(S_3) -> R(A_5) mapping irreducible
   characters to genuine irreducible characters (all +1 signs), extending
   induction on cf(S_3)^0, satisfying the Green-correspondence projective
   decompositions rho^{A_5} = g(rho) + Phi and g(rho)_{S_3} = rho + Gamma with
   genuine 3-projective characters Phi, Gamma, and forming a Broue perfect
   isometry (separation + 3-local integrality).
4. General phenomenon and contrast witness (G = A_5, p = 5, H = D_{10}):
   (a) Existence of a Broue perfect isometry I on R(D_{10}) -> R(A_5) with
       signs (plus or minus 1) extending induction on cf(D_{10})^0 and
       satisfying separation + 5-local integrality.
   (b) Non-existence of any isometry g on R(D_{10}) -> R(A_5) extending
       induction on cf(D_{10})^0 that maps every irreducible character of
       D_{10} to a genuine (non-negative) character of A_5.
-/

/-- The ring Z[phi] where phi^2 = phi + 1, represented as a + b * phi. -/
structure ZPhi where
  re : Int
  im : Int
  deriving DecidableEq

namespace ZPhi

def zero : ZPhi := ⟨0, 0⟩
def one : ZPhi := ⟨1, 0⟩
def phi : ZPhi := ⟨0, 1⟩
/-- The Galois conjugate phiBar = 1 - phi = (1 - sqrt(5)) / 2. -/
def phiBar : ZPhi := ⟨1, -1⟩

def ofInt (n : Int) : ZPhi := ⟨n, 0⟩
def ofNat (n : Nat) : ZPhi := ⟨(n : Int), 0⟩

def add (x y : ZPhi) : ZPhi := ⟨x.re + y.re, x.im + y.im⟩
def neg (x : ZPhi) : ZPhi := ⟨-x.re, -x.im⟩
def sub (x y : ZPhi) : ZPhi := ⟨x.re - y.re, x.im - y.im⟩
/-- Multiplication using phi^2 = phi + 1. -/
def mul (x y : ZPhi) : ZPhi :=
  ⟨x.re * y.re + x.im * y.im, x.re * y.im + x.im * y.re + x.im * y.im⟩

def smulInt (k : Int) (x : ZPhi) : ZPhi := ⟨k * x.re, k * x.im⟩
def smulNat (k : Nat) (x : ZPhi) : ZPhi := ⟨(k : Int) * x.re, (k : Int) * x.im⟩

/-- Divisibility of both Z-basis coordinates by an integer d. -/
def dvdInt (d : Int) (x : ZPhi) : Prop :=
  d ∣ x.re ∧ d ∣ x.im

end ZPhi

/-- Sum of a ZPhi-valued function over Fin n. -/
def sumFin : {n : Nat} → (Fin n → ZPhi) → ZPhi
  | 0, _ => ZPhi.zero
  | n + 1, f => ZPhi.add (sumFin (fun i : Fin n => f i.castSucc)) (f (Fin.last n))

/-- Standard basis vector e_i in Fin n -> ZPhi. -/
def stdBasis {n : Nat} (i : Fin n) : Fin n → ZPhi :=
  fun j => if j = i then ZPhi.one else ZPhi.zero

/-- Pointwise operations on functions Fin n -> ZPhi. -/
def cfAdd {n : Nat} (f g : Fin n → ZPhi) : Fin n → ZPhi :=
  fun c => ZPhi.add (f c) (g c)

def cfSub {n : Nat} (f g : Fin n → ZPhi) : Fin n → ZPhi :=
  fun c => ZPhi.sub (f c) (g c)

def cfSmul {n : Nat} (a : ZPhi) (f : Fin n → ZPhi) : Fin n → ZPhi :=
  fun c => ZPhi.mul a (f c)

def cfSmulInt {n : Nat} (k : Int) (f : Fin n → ZPhi) : Fin n → ZPhi :=
  fun c => ZPhi.smulInt k (f c)

/-- Z[phi]-linearity of a map between free Z[phi]-modules. -/
def IsZPhiLinear {m n : Nat} (T : (Fin m → ZPhi) → (Fin n → ZPhi)) : Prop :=
  (∀ f g, T (cfAdd f g) = cfAdd (T f) (T g)) ∧
  (∀ a f, T (cfSmul a f) = cfSmul a (T f))

/-- Scaled class-function inner product: sum_c w(c) * f(c) * g(c) in Z[phi].
    This equals |G| * <f, g>_G for real-valued characters in Z[phi]. -/
def scaledIP {n : Nat} (w : Fin n → Nat) (f g : Fin n → ZPhi) : ZPhi :=
  sumFin (fun c => ZPhi.smulNat (w c) (ZPhi.mul (f c) (g c)))

/-- A class-function space with positive class sizes and a p-regularity predicate. -/
structure ClassSpace (n : Nat) where
  classSize : Fin n → Nat
  classSize_pos : ∀ c, 0 < classSize c
  order : Nat
  order_pos : 0 < order
  isPReg : Fin n → Bool

def VanishesOnPReg {n : Nat} (S : ClassSpace n) (f : Fin n → ZPhi) : Prop :=
  ∀ c, S.isPReg c = true → f c = ZPhi.zero

def VanishesOnPSing {n : Nat} (S : ClassSpace n) (f : Fin n → ZPhi) : Prop :=
  ∀ c, S.isPReg c = false → f c = ZPhi.zero

/-- General Green-correspondence character shadow theorem:
    If Ind maps cf(H)^0 into cf(G)^0 isometrically (scaled by index idx > 0)
    and g : cf(H) -> cf(G) is an isometry such that Ind(theta) - g(theta)
    vanishes on p-singular classes for every theta in cf(H)^0, then g extends
    induction on cf(H)^0. -/
def GreenIsometryExtendsInduction : Prop :=
  ∀ (m n idx : Nat) (H : ClassSpace m) (G : ClassSpace n)
    (Ind g : (Fin m → ZPhi) → (Fin n → ZPhi)),
    0 < idx →
    (∀ θ, VanishesOnPReg H θ → VanishesOnPReg G (Ind θ)) →
    (∀ θ, VanishesOnPReg H θ →
      scaledIP G.classSize (Ind θ) (Ind θ) =
      ZPhi.smulNat idx (scaledIP H.classSize θ θ)) →
    (∀ α β, scaledIP G.classSize (g α) (g β) =
      ZPhi.smulNat idx (scaledIP H.classSize α β)) →
    (∀ θ, VanishesOnPReg H θ → VanishesOnPSing G (cfSub (Ind θ) (g θ))) →
    (∀ θ, VanishesOnPReg H θ → g θ = Ind θ)

/-! ## Concrete data for G = A_5, H_3 = S_3 (p = 3), and H_5 = D_{10} (p = 5) -/

/-- Conjugacy classes of A_5: 0=1, 1=2, 2=3, 3=5A, 4=5B. -/
def a5ClassSize : Fin 5 → Nat
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 15
  | ⟨2, _⟩ => 20
  | ⟨3, _⟩ => 12
  | ⟨4, _⟩ => 12

def a5CentSize : Fin 5 → Nat
  | ⟨0, _⟩ => 60
  | ⟨1, _⟩ => 4
  | ⟨2, _⟩ => 3
  | ⟨3, _⟩ => 5
  | ⟨4, _⟩ => 5

def a5Is3Reg : Fin 5 → Bool
  | ⟨2, _⟩ => false
  | _ => true

def a5Is5Reg : Fin 5 → Bool
  | ⟨3, _⟩ => false
  | ⟨4, _⟩ => false
  | _ => true

def a5Space3 : ClassSpace 5 where
  classSize := a5ClassSize
  classSize_pos := fun ⟨c, hc⟩ => by
    match c, hc with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => exact Nat.zero_lt_succ _
  order := 60
  order_pos := by decide
  isPReg := a5Is3Reg

def a5Space5 : ClassSpace 5 where
  classSize := a5ClassSize
  classSize_pos := fun ⟨c, hc⟩ => by
    match c, hc with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => exact Nat.zero_lt_succ _
  order := 60
  order_pos := by decide
  isPReg := a5Is5Reg

/-- Irreducible character table of A_5:
    0 = chi_1 (deg 1), 1 = chi_2 (deg 3, phi on 5A), 2 = chi_3 (deg 3, phiBar on 5A),
    3 = chi_5 (deg 4), 4 = chi_6 (deg 5). -/
def a5Char : Fin 5 → Fin 5 → ZPhi
  | ⟨0, _⟩, _ => ZPhi.one
  | ⟨1, _⟩, ⟨0, _⟩ => ZPhi.ofInt 3
  | ⟨1, _⟩, ⟨1, _⟩ => ZPhi.ofInt (-1)
  | ⟨1, _⟩, ⟨2, _⟩ => ZPhi.zero
  | ⟨1, _⟩, ⟨3, _⟩ => ZPhi.phi
  | ⟨1, _⟩, ⟨4, _⟩ => ZPhi.phiBar
  | ⟨2, _⟩, ⟨0, _⟩ => ZPhi.ofInt 3
  | ⟨2, _⟩, ⟨1, _⟩ => ZPhi.ofInt (-1)
  | ⟨2, _⟩, ⟨2, _⟩ => ZPhi.zero
  | ⟨2, _⟩, ⟨3, _⟩ => ZPhi.phiBar
  | ⟨2, _⟩, ⟨4, _⟩ => ZPhi.phi
  | ⟨3, _⟩, ⟨0, _⟩ => ZPhi.ofInt 4
  | ⟨3, _⟩, ⟨1, _⟩ => ZPhi.zero
  | ⟨3, _⟩, ⟨2, _⟩ => ZPhi.one
  | ⟨3, _⟩, ⟨3, _⟩ => ZPhi.ofInt (-1)
  | ⟨3, _⟩, ⟨4, _⟩ => ZPhi.ofInt (-1)
  | ⟨4, _⟩, ⟨0, _⟩ => ZPhi.ofInt 5
  | ⟨4, _⟩, ⟨1, _⟩ => ZPhi.one
  | ⟨4, _⟩, ⟨2, _⟩ => ZPhi.ofInt (-1)
  | ⟨4, _⟩, ⟨3, _⟩ => ZPhi.zero
  | ⟨4, _⟩, ⟨4, _⟩ => ZPhi.zero

/-- The 4 projective indecomposable characters (3-PIMs) of A_5:
    Phi_1 = chi_1 + chi_6, Phi_4 = chi_5 + chi_6, Phi_2 = chi_2, Phi_3 = chi_3. -/
def a5PIM3 : Fin 4 → Fin 5 → ZPhi
  | ⟨0, _⟩ => cfAdd (a5Char ⟨0, by decide⟩) (a5Char ⟨4, by decide⟩)
  | ⟨1, _⟩ => cfAdd (a5Char ⟨3, by decide⟩) (a5Char ⟨4, by decide⟩)
  | ⟨2, _⟩ => a5Char ⟨1, by decide⟩
  | ⟨3, _⟩ => a5Char ⟨2, by decide⟩

/-- Conjugacy classes of H_3 = S_3: 0=1 (size 1), 1=2 (size 3), 2=3 (size 2). -/
def s3ClassSize : Fin 3 → Nat
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 3
  | ⟨2, _⟩ => 2

def s3CentSize : Fin 3 → Nat
  | ⟨0, _⟩ => 6
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 3

def s3Is3Reg : Fin 3 → Bool
  | ⟨2, _⟩ => false
  | _ => true

def s3Space3 : ClassSpace 3 where
  classSize := s3ClassSize
  classSize_pos := fun ⟨c, hc⟩ => by
    match c, hc with
    | 0, _ | 1, _ | 2, _ => exact Nat.zero_lt_succ _
  order := 6
  order_pos := by decide
  isPReg := s3Is3Reg

/-- Irreducible character table of S_3: 0=rho_1, 1=rho_2, 2=rho_3. -/
def s3Char : Fin 3 → Fin 3 → ZPhi
  | ⟨0, _⟩, _ => ZPhi.one
  | ⟨1, _⟩, ⟨0, _⟩ => ZPhi.one
  | ⟨1, _⟩, ⟨1, _⟩ => ZPhi.ofInt (-1)
  | ⟨1, _⟩, ⟨2, _⟩ => ZPhi.one
  | ⟨2, _⟩, ⟨0, _⟩ => ZPhi.ofInt 2
  | ⟨2, _⟩, ⟨1, _⟩ => ZPhi.zero
  | ⟨2, _⟩, ⟨2, _⟩ => ZPhi.ofInt (-1)

/-- The 2 projective indecomposable characters (3-PIMs) of S_3:
    Psi_1 = rho_1 + rho_3, Psi_2 = rho_2 + rho_3. -/
def s3PIM3 : Fin 2 → Fin 3 → ZPhi
  | ⟨0, _⟩ => cfAdd (s3Char ⟨0, by decide⟩) (s3Char ⟨2, by decide⟩)
  | ⟨1, _⟩ => cfAdd (s3Char ⟨1, by decide⟩) (s3Char ⟨2, by decide⟩)

/-- Restriction from A_5 to S_3 (classes 1, 2, 3 of S_3 embed into 1, 2, 3 of A_5). -/
def resS3 (f : Fin 5 → ZPhi) : Fin 3 → ZPhi
  | ⟨0, _⟩ => f ⟨0, by decide⟩
  | ⟨1, _⟩ => f ⟨1, by decide⟩
  | ⟨2, _⟩ => f ⟨2, by decide⟩

/-- Induction from S_3 to A_5:
    theta^{A_5}(c) = (|A_5| / (|S_3| * |c|)) * sum_{d -> c} |d| * theta(d),
    giving (10 * theta(1), 2 * theta(2), 1 * theta(3), 0, 0). -/
def indS3 (θ : Fin 3 → ZPhi) : Fin 5 → ZPhi
  | ⟨0, _⟩ => ZPhi.smulNat 10 (θ ⟨0, by decide⟩)
  | ⟨1, _⟩ => ZPhi.smulNat 2 (θ ⟨1, by decide⟩)
  | ⟨2, _⟩ => θ ⟨2, by decide⟩
  | ⟨3, _⟩ => ZPhi.zero
  | ⟨4, _⟩ => ZPhi.zero

/-- Conjugacy classes of H_5 = D_{10}: 0=1 (size 1), 1=2 (size 5), 2=5A (size 2), 3=5B (size 2). -/
def d10ClassSize : Fin 4 → Nat
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 5
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 2

def d10CentSize : Fin 4 → Nat
  | ⟨0, _⟩ => 10
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 5
  | ⟨3, _⟩ => 5

def d10Is5Reg : Fin 4 → Bool
  | ⟨2, _⟩ => false
  | ⟨3, _⟩ => false
  | _ => true

def d10Space5 : ClassSpace 4 where
  classSize := d10ClassSize
  classSize_pos := fun ⟨c, hc⟩ => by
    match c, hc with
    | 0, _ | 1, _ | 2, _ | 3, _ => exact Nat.zero_lt_succ _
  order := 10
  order_pos := by decide
  isPReg := d10Is5Reg

/-- Irreducible character table of D_{10}:
    0 = tau_1, 1 = tau_2, 2 = tau_3 (2*cos(2pi/5) = phi-1 on 5A),
    3 = tau_4 (2*cos(4pi/5) = phiBar-1 on 5A). -/
def d10Char : Fin 4 → Fin 4 → ZPhi
  | ⟨0, _⟩, _ => ZPhi.one
  | ⟨1, _⟩, ⟨0, _⟩ => ZPhi.one
  | ⟨1, _⟩, ⟨1, _⟩ => ZPhi.ofInt (-1)
  | ⟨1, _⟩, ⟨2, _⟩ => ZPhi.one
  | ⟨1, _⟩, ⟨3, _⟩ => ZPhi.one
  | ⟨2, _⟩, ⟨0, _⟩ => ZPhi.ofInt 2
  | ⟨2, _⟩, ⟨1, _⟩ => ZPhi.zero
  | ⟨2, _⟩, ⟨2, _⟩ => ZPhi.sub ZPhi.phi ZPhi.one
  | ⟨2, _⟩, ⟨3, _⟩ => ZPhi.sub ZPhi.phiBar ZPhi.one
  | ⟨3, _⟩, ⟨0, _⟩ => ZPhi.ofInt 2
  | ⟨3, _⟩, ⟨1, _⟩ => ZPhi.zero
  | ⟨3, _⟩, ⟨2, _⟩ => ZPhi.sub ZPhi.phiBar ZPhi.one
  | ⟨3, _⟩, ⟨3, _⟩ => ZPhi.sub ZPhi.phi ZPhi.one

/-- Restriction from A_5 to D_{10} (classes 1, 2, 5A, 5B of D_{10} embed into 1, 2, 5A, 5B of A_5). -/
def resD10 (f : Fin 5 → ZPhi) : Fin 4 → ZPhi
  | ⟨0, _⟩ => f ⟨0, by decide⟩
  | ⟨1, _⟩ => f ⟨1, by decide⟩
  | ⟨2, _⟩ => f ⟨3, by decide⟩
  | ⟨3, _⟩ => f ⟨4, by decide⟩

/-- Induction from D_{10} to A_5:
    theta^{A_5}(c) = (|A_5| / (|D_{10}| * |c|)) * sum_{d -> c} |d| * theta(d),
    giving (6 * theta(1), 2 * theta(2), 0, 1 * theta(5A), 1 * theta(5B)). -/
def indD10 (θ : Fin 4 → ZPhi) : Fin 5 → ZPhi
  | ⟨0, _⟩ => ZPhi.smulNat 6 (θ ⟨0, by decide⟩)
  | ⟨1, _⟩ => ZPhi.smulNat 2 (θ ⟨1, by decide⟩)
  | ⟨2, _⟩ => ZPhi.zero
  | ⟨3, _⟩ => θ ⟨2, by decide⟩
  | ⟨4, _⟩ => θ ⟨3, by decide⟩

/-- Evaluate a virtual character (coefficients in Irr) as a class function. -/
def evalChar {k n : Nat} (basis : Fin k → Fin n → ZPhi) (coeffs : Fin k → ZPhi) : Fin n → ZPhi :=
  fun c => sumFin (fun i => ZPhi.mul (coeffs i) (basis i c))

def evalA5 (coeffs : Fin 5 → ZPhi) : Fin 5 → ZPhi := evalChar a5Char coeffs
def evalS3 (coeffs : Fin 3 → ZPhi) : Fin 3 → ZPhi := evalChar s3Char coeffs
def evalD10 (coeffs : Fin 4 → ZPhi) : Fin 4 → ZPhi := evalChar d10Char coeffs

/-- Linear combination of a family of class functions with Nat coefficients. -/
def natLinComb {k n : Nat} (coeffs : Fin k → Nat) (basis : Fin k → Fin n → ZPhi) : Fin n → ZPhi :=
  fun c => sumFin (fun i => ZPhi.smulNat (coeffs i) (basis i c))

/-- Genuine character of A_5: non-negative integer combination of Irr(A_5). -/
def IsGenuineA5Char (f : Fin 5 → ZPhi) : Prop :=
  ∃ m : Fin 5 → Nat, f = natLinComb m a5Char

/-- Genuine 3-projective character of A_5: non-negative integer combination of 3-PIMs of A_5. -/
def IsA5Proj3Char (f : Fin 5 → ZPhi) : Prop :=
  ∃ m : Fin 4 → Nat, f = natLinComb m a5PIM3

/-- Genuine 3-projective character of S_3: non-negative integer combination of 3-PIMs of S_3. -/
def IsS3Proj3Char (f : Fin 3 → ZPhi) : Prop :=
  ∃ m : Fin 2 → Nat, f = natLinComb m s3PIM3

/-- Character-table orthogonality for A_5, S_3, D_{10} and Frobenius reciprocity. -/
def CharacterTableLaws : Prop :=
  (∀ i j : Fin 5, scaledIP a5ClassSize (a5Char i) (a5Char j) =
    if i = j then ZPhi.ofNat 60 else ZPhi.zero) ∧
  (∀ i j : Fin 3, scaledIP s3ClassSize (s3Char i) (s3Char j) =
    if i = j then ZPhi.ofNat 6 else ZPhi.zero) ∧
  (∀ i j : Fin 4, scaledIP d10ClassSize (d10Char i) (d10Char j) =
    if i = j then ZPhi.ofNat 10 else ZPhi.zero) ∧
  (∀ α β, scaledIP a5ClassSize (indS3 α) β =
    ZPhi.smulNat 10 (scaledIP s3ClassSize α (resS3 β))) ∧
  (∀ α β, scaledIP a5ClassSize (indD10 α) β =
    ZPhi.smulNat 6 (scaledIP d10ClassSize α (resD10 β)))

/-- The p = 3, H = S_3 positive theorem:
    Existence of a Z[phi]-linear isometry g : R(S_3) -> R(A_5) mapping
    irreducibles to genuine irreducibles (all +1 signs), extending induction on
    cf(S_3)^0, satisfying the Green-correspondence projective character
    decompositions for both induction and restriction, and forming a Broue
    perfect isometry (separation and 3-local integrality). -/
def A5_P3_PositiveIsometry : Prop :=
  ∃ (g : (Fin 3 → ZPhi) → (Fin 5 → ZPhi)) (σ : Fin 3 → Fin 5),
    IsZPhiLinear g ∧
    (∀ α β, scaledIP a5ClassSize (evalA5 (g α)) (evalA5 (g β)) =
      ZPhi.smulNat 10 (scaledIP s3ClassSize (evalS3 α) (evalS3 β))) ∧
    (∀ i, evalA5 (g (stdBasis i)) = a5Char (σ i)) ∧
    (∀ θ, VanishesOnPReg s3Space3 (evalS3 θ) →
      evalA5 (g θ) = indS3 (evalS3 θ)) ∧
    (∀ i, ∃ Φ, IsA5Proj3Char Φ ∧ VanishesOnPSing a5Space3 Φ ∧
      indS3 (s3Char i) = cfAdd (evalA5 (g (stdBasis i))) Φ) ∧
    (∀ i, ∃ Γ, IsS3Proj3Char Γ ∧ VanishesOnPSing s3Space3 Γ ∧
      resS3 (evalA5 (g (stdBasis i))) = cfAdd (s3Char i) Γ) ∧
    (∀ x : Fin 5, ∀ y : Fin 3,
      let μ := sumFin (fun i : Fin 3 =>
        ZPhi.mul (evalA5 (g (stdBasis i)) x) (s3Char i y))
      (a5Is3Reg x ≠ s3Is3Reg y → μ = ZPhi.zero) ∧
      ((3 ∣ a5CentSize x ∨ 3 ∣ s3CentSize y) → ZPhi.dvdInt 3 μ))

/-- The p = 5, H = D_{10} general-phenomenon theorem:
    Existence of a Broue signed perfect isometry I : R(D_{10}) -> R(A_5)
    mapping Irr(D_{10}) to (plus or minus 1) * Irr(A_5), extending induction on
    cf(D_{10})^0, and satisfying separation and 5-local integrality. -/
def A5_P5_SignedPerfectIsometry : Prop :=
  ∃ (I : (Fin 4 → ZPhi) → (Fin 5 → ZPhi)) (ε : Fin 4 → Int) (τ : Fin 4 → Fin 5),
    IsZPhiLinear I ∧
    (∀ i, ε i = 1 ∨ ε i = -1) ∧
    (∀ α β, scaledIP a5ClassSize (evalA5 (I α)) (evalA5 (I β)) =
      ZPhi.smulNat 6 (scaledIP d10ClassSize (evalD10 α) (evalD10 β))) ∧
    (∀ i, evalA5 (I (stdBasis i)) = cfSmulInt (ε i) (a5Char (τ i))) ∧
    (∀ θ, VanishesOnPReg d10Space5 (evalD10 θ) →
      evalA5 (I θ) = indD10 (evalD10 θ)) ∧
    (∀ x : Fin 5, ∀ y : Fin 4,
      let μ := sumFin (fun i : Fin 4 =>
        ZPhi.mul (evalA5 (I (stdBasis i)) x) (d10Char i y))
      (a5Is5Reg x ≠ d10Is5Reg y → μ = ZPhi.zero) ∧
      ((5 ∣ a5CentSize x ∨ 5 ∣ d10CentSize y) → ZPhi.dvdInt 5 μ))

/-- The p = 5, H = D_{10} contrast witness:
    NO Z[phi]-linear isometry g : R(D_{10}) -> R(A_5) extending induction on
    cf(D_{10})^0 can map every irreducible character of D_{10} to a genuine
    (non-negative) character of A_5. Signs (-1) are genuinely necessary. -/
def A5_P5_NoPositiveIsometry : Prop :=
  ¬ ∃ (g : (Fin 4 → ZPhi) → (Fin 5 → ZPhi)),
      IsZPhiLinear g ∧
      (∀ α β, scaledIP a5ClassSize (evalA5 (g α)) (evalA5 (g β)) =
        ZPhi.smulNat 6 (scaledIP d10ClassSize (evalD10 α) (evalD10 β))) ∧
      (∀ i, IsGenuineA5Char (evalA5 (g (stdBasis i)))) ∧
      (∀ θ, VanishesOnPReg d10Space5 (evalD10 θ) →
        evalA5 (g θ) = indD10 (evalD10 θ))

/-- Main theorem for MathOverflow 504364 combining:
    1. Exact character-table orthogonality and Frobenius reciprocity for A_5, S_3, D_{10},
    2. The general Green-correspondence character shadow theorem,
    3. The positive p = 3, H = S_3 genuine-character perfect isometry with Green decompositions,
    4. The general p = 5, H = D_{10} signed Broue perfect isometry, and
    5. The contrast impossibility of a sign-free genuine-character isometry for p = 5, H = D_{10}. -/
theorem main :
    CharacterTableLaws ∧
    GreenIsometryExtendsInduction ∧
    A5_P3_PositiveIsometry ∧
    A5_P5_SignedPerfectIsometry ∧
    A5_P5_NoPositiveIsometry := by
  sorry

end OMA.S_mo_504364
