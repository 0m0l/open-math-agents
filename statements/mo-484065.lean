import Mathlib.Logic.Basic

/-
Formalization of MathOverflow 484065 ("Can I get a spherical coordinate from a real cocycle?"):
In Topological Data Analysis (TDA), circular coordinates on a simplicial complex K (such as a
Vietoris-Rips complex X_eps) are constructed from a 1-cocycle by mapping to S^1 = R / Z, whereas
spherical coordinates map K -> S^2 from an integral 2-cocycle via Brown representability
(K -> K(Z, 2) ~ CP^infty lifted to S^2). The question asks whether one can construct a map
Delta_2 -> S^2 or S^2 -> S^2 of arbitrary real degree d, or obtain a spherical coordinate map
K -> S^2 from an arbitrary real 2-cocycle alpha in H^2(K; R).

We formalize the complete cohomological mechanism and integrality obstruction from first
principles over arbitrary commutative rings R (including Q and R):
(1) Simplicial chain/cochain complex and Kronecker pairing duality: on any finite ordered
    simplicial complex K, delta^1 o delta^0 = 0, delta^2 o delta^1 = 0, and
    <delta^k eta, c> = <eta, partial_{k+1} c> for k = 0, 1, 2; hence cohomologous cocycles
    have identical periods on every integral cycle.
(2) Degree-1 circular coordinates (S^1 = R / Z): smoothing an integral 1-cocycle alpha_0 by
    any coboundary delta^0 f always yields a compatible vertex phase lift theta = f (matching
    edge windings modulo Z); conversely, any 1-cocycle admitting a compatible circular lift
    must have integral periods on every integral 1-cycle.
(3) Degree-2 integrality obstruction on S^2 = partial Delta_3: the fundamental 2-cycle [S^2]
    generates Z_2(partial Delta_3; Z) = Z * [S^2]. Consequently, for any cycle-preserving map
    Phi : Z_2(K; Z) -> Z_2(partial Delta_3; Z) and any normalized fundamental cocycle
    omega_{S^2} (<omega_{S^2}, [S^2]> = 1), every pulled-back period <omega_{S^2}, Phi(z)> is
    an integer (in particular, every self-map S^2 -> S^2 has integer degree). Moreover, any
    2-cocycle cohomologous to an integral 2-cocycle has integral periods on all 2-cycles.
(4) Exact characterization and explicit non-integral obstruction on S^2 = partial Delta_3:
    over any commutative ring R, a 2-cocycle beta on partial Delta_3 is cohomologous to an
    integral 2-cocycle if and only if its period <beta, [S^2]> lies in the image of Z -> R.
    Whenever R contains a non-integral half (such as Q or R, which we explicitly witness),
    there is an explicit 2-cocycle beta_{1/2} on partial Delta_3 with period 1/2 that is not
    cohomologous to any integral 2-cocycle and cannot be realized as the pullback of
    omega_{S^2} by any self-map of S^2.
-/

namespace OMA.S_mo_484065

/-- A commutative ring with unity. -/
structure CommRing where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  add_comm : ∀ a b, add a b = add b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- Subtraction in a commutative ring R. -/
def rsub (R : CommRing) (a b : R.Carrier) : R.Carrier :=
  R.add a (R.neg b)

/-- Canonical natural-number cast N -> R. -/
def natCast (R : CommRing) : Nat → R.Carrier
  | 0 => R.zero
  | k + 1 => R.add (natCast R k) R.one

/-- Canonical integer cast Z -> R. -/
def intCast (R : CommRing) : Int → R.Carrier
  | Int.ofNat k => natCast R k
  | Int.negSucc k => R.neg (natCast R (k + 1))

/-- Finite sum over Fin n in a commutative ring R. -/
def sumFin (R : CommRing) : ∀ (n : Nat), (Fin n → R.Carrier) → R.Carrier
  | 0, _ => R.zero
  | n + 1, f => R.add (f ⟨0, Nat.zero_lt_succ n⟩) (sumFin R n (fun i => f i.succ))

/-- Finite sum over Fin n in Z. -/
def sumFinInt : ∀ (n : Nat), (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => f ⟨0, Nat.zero_lt_succ n⟩ + sumFinInt n (fun i => f i.succ)

/-- 3-skeleton of a finite ordered simplicial complex on vertex set Fin n. -/
structure SimplicialComplex (n : Nat) where
  hasEdge : Fin n → Fin n → Bool
  hasFace : Fin n → Fin n → Fin n → Bool
  hasTet : Fin n → Fin n → Fin n → Fin n → Bool
  face_edges : ∀ a b c, hasFace a b c = true →
    hasEdge a b = true ∧ hasEdge b c = true ∧ hasEdge a c = true
  tet_faces : ∀ a b c d, hasTet a b c d = true →
    hasFace b c d = true ∧ hasFace a c d = true ∧
    hasFace a b d = true ∧ hasFace a b c = true

/-- Integral k-chains on vertex set Fin n (k = 0, 1, 2, 3). -/
def Chain0 (n : Nat) : Type := Fin n → Int
def Chain1 (n : Nat) : Type := Fin n → Fin n → Int
def Chain2 (n : Nat) : Type := Fin n → Fin n → Fin n → Int
def Chain3 (n : Nat) : Type := Fin n → Fin n → Fin n → Fin n → Int

/-- Simplicial boundary partial_1 : C_1(K; Z) -> C_0(K; Z). -/
def bdry1 {n : Nat} (K : SimplicialComplex n) (c : Chain1 n) : Chain0 n :=
  fun v =>
    sumFinInt n (fun a => if K.hasEdge a v then c a v else 0) -
    sumFinInt n (fun b => if K.hasEdge v b then c v b else 0)

/-- Simplicial boundary partial_2 : C_2(K; Z) -> C_1(K; Z). -/
def bdry2 {n : Nat} (K : SimplicialComplex n) (c : Chain2 n) : Chain1 n :=
  fun u v =>
    sumFinInt n (fun a => if K.hasFace a u v then c a u v else 0) -
    sumFinInt n (fun b => if K.hasFace u b v then c u b v else 0) +
    sumFinInt n (fun d => if K.hasFace u v d then c u v d else 0)

/-- Simplicial boundary partial_3 : C_3(K; Z) -> C_2(K; Z). -/
def bdry3 {n : Nat} (K : SimplicialComplex n) (c : Chain3 n) : Chain2 n :=
  fun u v w =>
    sumFinInt n (fun a => if K.hasTet a u v w then c a u v w else 0) -
    sumFinInt n (fun b => if K.hasTet u b v w then c u b v w else 0) +
    sumFinInt n (fun d => if K.hasTet u v d w then c u v d w else 0) -
    sumFinInt n (fun e => if K.hasTet u v w e then c u v w e else 0)

/-- Integral 1-cycle condition partial_1(z) = 0. -/
def IsCycle1 {n : Nat} (K : SimplicialComplex n) (z : Chain1 n) : Prop :=
  ∀ v : Fin n, bdry1 K z v = 0

/-- Integral 2-cycle condition partial_2(z) = 0. -/
def IsCycle2 {n : Nat} (K : SimplicialComplex n) (z : Chain2 n) : Prop :=
  ∀ u v : Fin n, bdry2 K z u v = 0

/-- R-valued k-cochains on vertex set Fin n (k = 0, 1, 2, 3). -/
def Cochain0 (R : CommRing) (n : Nat) : Type := Fin n → R.Carrier
def Cochain1 (R : CommRing) (n : Nat) : Type := Fin n → Fin n → R.Carrier
def Cochain2 (R : CommRing) (n : Nat) : Type := Fin n → Fin n → Fin n → R.Carrier
def Cochain3 (R : CommRing) (n : Nat) : Type := Fin n → Fin n → Fin n → Fin n → R.Carrier

/-- Simplicial coboundary delta^0 : C^0(K; R) -> C^1(K; R). -/
def cobdry0 (R : CommRing) {n : Nat} (K : SimplicialComplex n)
    (f : Cochain0 R n) : Cochain1 R n :=
  fun a b => if K.hasEdge a b then rsub R (f b) (f a) else R.zero

/-- Simplicial coboundary delta^1 : C^1(K; R) -> C^2(K; R). -/
def cobdry1 (R : CommRing) {n : Nat} (K : SimplicialComplex n)
    (α : Cochain1 R n) : Cochain2 R n :=
  fun a b c => if K.hasFace a b c then R.add (rsub R (α b c) (α a c)) (α a b) else R.zero

/-- Simplicial coboundary delta^2 : C^2(K; R) -> C^3(K; R). -/
def cobdry2 (R : CommRing) {n : Nat} (K : SimplicialComplex n)
    (β : Cochain2 R n) : Cochain3 R n :=
  fun a b c d =>
    if K.hasTet a b c d then
      rsub R (R.add (β b c d) (β a b d)) (R.add (β a c d) (β a b c))
    else R.zero

/-- R-valued 2-cocycle condition delta^2(beta) = 0. -/
def IsCocycle2 (R : CommRing) {n : Nat} (K : SimplicialComplex n)
    (β : Cochain2 R n) : Prop :=
  ∀ a b c d : Fin n, cobdry2 R K β a b c d = R.zero

/-- Kronecker pairing <f, c>_0 in R. -/
def pair0 (R : CommRing) {n : Nat} (f : Cochain0 R n) (c : Chain0 n) : R.Carrier :=
  sumFin R n (fun a => R.mul (intCast R (c a)) (f a))

/-- Kronecker pairing <alpha, c>_1 in R. -/
def pair1 (R : CommRing) {n : Nat} (K : SimplicialComplex n)
    (α : Cochain1 R n) (c : Chain1 n) : R.Carrier :=
  sumFin R n (fun a => sumFin R n (fun b =>
    if K.hasEdge a b then R.mul (intCast R (c a b)) (α a b) else R.zero))

/-- Kronecker pairing <beta, c>_2 in R. -/
def pair2 (R : CommRing) {n : Nat} (K : SimplicialComplex n)
    (β : Cochain2 R n) (c : Chain2 n) : R.Carrier :=
  sumFin R n (fun a => sumFin R n (fun b => sumFin R n (fun d =>
    if K.hasFace a b d then R.mul (intCast R (c a b d)) (β a b d) else R.zero)))

/-- Kronecker pairing <gamma, c>_3 in R. -/
def pair3 (R : CommRing) {n : Nat} (K : SimplicialComplex n)
    (γ : Cochain3 R n) (c : Chain3 n) : R.Carrier :=
  sumFin R n (fun a => sumFin R n (fun b => sumFin R n (fun d => sumFin R n (fun e =>
    if K.hasTet a b d e then R.mul (intCast R (c a b d e)) (γ a b d e) else R.zero))))

/-- Compatible circular coordinate lift theta : V -> R for a 1-cochain alpha (modulo Z). -/
def HasCircularLift (R : CommRing) {n : Nat} (K : SimplicialComplex n)
    (α : Cochain1 R n) (θ : Cochain0 R n) : Prop :=
  ∀ a b : Fin n, K.hasEdge a b = true →
    ∃ m : Int, rsub R (α a b) (rsub R (θ b) (θ a)) = intCast R m

/-- Triangulated 2-sphere S^2 = partial Delta_3 (4 vertices, 6 edges, 4 faces, 0 tetrahedra). -/
def sphereS2 : SimplicialComplex 4 where
  hasEdge := fun a b => decide (a.val < b.val)
  hasFace := fun a b c => decide (a.val < b.val ∧ b.val < c.val)
  hasTet := fun _ _ _ _ => false
  face_edges := fun a b c h => by
    have hlt := of_decide_eq_true h
    exact ⟨decide_eq_true hlt.1, decide_eq_true hlt.2, decide_eq_true (Nat.lt_trans hlt.1 hlt.2)⟩
  tet_faces := fun _ _ _ _ h => Bool.noConfusion h

/-- Fundamental 2-cycle [S^2] = [1,2,3] - [0,2,3] + [0,1,3] - [0,1,2] on partial Delta_3. -/
def fundCycleS2 : Chain2 4 :=
  fun a b c =>
    if a.val = 1 ∧ b.val = 2 ∧ c.val = 3 then 1
    else if a.val = 0 ∧ b.val = 2 ∧ c.val = 3 then -1
    else if a.val = 0 ∧ b.val = 1 ∧ c.val = 3 then 1
    else if a.val = 0 ∧ b.val = 1 ∧ c.val = 2 then -1
    else 0

/--
Main theorem for MathOverflow 484065 ("Can I get a spherical coordinate from a real cocycle?"):
1. Simplicial cochain complex identities (delta^1 o delta^0 = 0, delta^2 o delta^1 = 0) and
   Kronecker pairing duality (<delta^k eta, c> = <eta, partial_{k+1} c> for k = 0, 1, 2).
2. Circular coordinates (degree 1): harmonic smoothing alpha_0 + delta^0 f of any integral
   1-cochain always admits a compatible circular lift theta = f; conversely, any 1-cochain
   admitting a compatible circular lift has integral periods on every integral 1-cycle.
3. Spherical integrality obstruction (degree 2): [S^2] is a 2-cycle generating Z_2(S^2; Z),
   every cycle-preserving map Phi : Z_2(K; Z) -> Z_2(S^2; Z) pulls back any normalized
   fundamental cocycle omega_{S^2} to an integral-period functional (so every self-map of S^2
   has integer degree), and every 2-cochain cohomologous to an integral 2-cochain has integral
   periods on every integral 2-cycle.
4. Exact integrality criterion on S^2 = partial Delta_3 over any commutative ring R, and
   explicit non-integral 2-cocycle obstruction over any commutative ring containing a
   non-integral half (such as Q or R), together with an explicit witness of such a ring.
-/
theorem main :
    -- (1) Simplicial cochain complex and Kronecker pairing duality
    (∀ (R : CommRing) (n : Nat) (K : SimplicialComplex n),
      (∀ (f : Cochain0 R n) (a b c : Fin n), cobdry1 R K (cobdry0 R K f) a b c = R.zero) ∧
      (∀ (α : Cochain1 R n) (a b c d : Fin n), cobdry2 R K (cobdry1 R K α) a b c d = R.zero) ∧
      (∀ (f : Cochain0 R n) (c : Chain1 n), pair1 R K (cobdry0 R K f) c = pair0 R f (bdry1 K c)) ∧
      (∀ (α : Cochain1 R n) (c : Chain2 n), pair2 R K (cobdry1 R K α) c = pair1 R K α (bdry2 K c)) ∧
      (∀ (β : Cochain2 R n) (c : Chain3 n), pair3 R K (cobdry2 R K β) c = pair2 R K β (bdry3 K c))) ∧
    -- (2) Degree-1 circular coordinates: smoothing yields a lift, and lifts force integral periods
    (∀ (R : CommRing) (n : Nat) (K : SimplicialComplex n),
      (∀ (α₀ : Chain1 n) (f : Cochain0 R n) (α : Cochain1 R n),
        (∀ a b : Fin n, K.hasEdge a b = true →
          α a b = R.add (intCast R (α₀ a b)) (cobdry0 R K f a b)) →
        HasCircularLift R K α f) ∧
      (∀ (α : Cochain1 R n) (θ : Cochain0 R n),
        HasCircularLift R K α θ →
        ∀ (z : Chain1 n), IsCycle1 K z → ∃ m : Int, pair1 R K α z = intCast R m)) ∧
    -- (3) Degree-2 integrality obstruction for spherical maps and integral-cohomology 2-cocycles
    (IsCycle2 sphereS2 fundCycleS2 ∧
      (∀ (z : Chain2 4), IsCycle2 sphereS2 z →
        ∃ d : Int, ∀ a b c : Fin 4, sphereS2.hasFace a b c = true →
          z a b c = d * fundCycleS2 a b c) ∧
      (∀ (R : CommRing) (n : Nat) (K : SimplicialComplex n)
         (Φ : Chain2 n → Chain2 4)
         (_hΦ : ∀ z : Chain2 n, IsCycle2 K z → IsCycle2 sphereS2 (Φ z))
         (ω : Cochain2 R 4)
         (_hω : pair2 R sphereS2 ω fundCycleS2 = R.one)
         (z : Chain2 n),
        IsCycle2 K z → ∃ d : Int, pair2 R sphereS2 ω (Φ z) = intCast R d) ∧
      (∀ (R : CommRing) (n : Nat) (K : SimplicialComplex n)
         (β : Cochain2 R n) (β₀ : Chain2 n) (η : Cochain1 R n),
        (∀ a b c : Fin n, K.hasFace a b c = true →
          β a b c = R.add (intCast R (β₀ a b c)) (cobdry1 R K η a b c)) →
        ∀ (z : Chain2 n), IsCycle2 K z → ∃ m : Int, pair2 R K β z = intCast R m)) ∧
    -- (4) Exact integrality criterion on S^2 = partial Delta_3 and explicit degree-1/2 obstruction
    ((∀ (R : CommRing) (β : Cochain2 R 4),
        (∃ (β₀ : Chain2 4) (η : Cochain1 R 4),
          ∀ a b c : Fin 4, sphereS2.hasFace a b c = true →
            β a b c = R.add (intCast R (β₀ a b c)) (cobdry1 R sphereS2 η a b c)) ↔
        (∃ m : Int, pair2 R sphereS2 β fundCycleS2 = intCast R m)) ∧
      (∀ (R : CommRing) (half : R.Carrier),
        R.add half half = R.one →
        (∀ m : Int, R.add (intCast R m) (intCast R m) ≠ R.one) →
        ∃ β : Cochain2 R 4,
          IsCocycle2 R sphereS2 β ∧
          pair2 R sphereS2 β fundCycleS2 = half ∧
          ¬ (∃ (β₀ : Chain2 4) (η : Cochain1 R 4),
              ∀ a b c : Fin 4, sphereS2.hasFace a b c = true →
                β a b c = R.add (intCast R (β₀ a b c)) (cobdry1 R sphereS2 η a b c)) ∧
          ∀ (Φ : Chain2 4 → Chain2 4),
            (∀ z : Chain2 4, IsCycle2 sphereS2 z → IsCycle2 sphereS2 (Φ z)) →
            ∀ (ω : Cochain2 R 4),
              pair2 R sphereS2 ω fundCycleS2 = R.one →
              pair2 R sphereS2 ω (Φ fundCycleS2) ≠ pair2 R sphereS2 β fundCycleS2) ∧
      (∃ (R : CommRing) (half : R.Carrier),
        R.add half half = R.one ∧
        ∀ m : Int, R.add (intCast R m) (intCast R m) ≠ R.one)) := by
  sorry

end OMA.S_mo_484065
