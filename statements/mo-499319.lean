import Mathlib.Logic.Equiv.Defs

/-!
# MathOverflow 499319: Nontrivial Vertex Basis Transformations Preserving $F$- and $R$-Symbols

Formalization of the vertex basis transformation equations for braided fusion / modular
tensor categories:
$$\sum_{\mu',\nu',\rho',\sigma'} U(a,b;e)_{\mu\mu'}\, U(e,c;d)_{\nu\nu'}\,
  (F^{abc}_d)_{(e,\mu',\nu'),(f,\rho',\sigma')}\,
  U^{-1}(b,c;f)_{\rho'\rho}\, U^{-1}(a,f;d)_{\sigma'\sigma}
  = (F^{abc}_d)_{(e,\mu,\nu),(f,\rho,\sigma)},$$
$$\sum_{\mu',\nu'} U(b,a;c)_{\mu\mu'}\, (R^{ab}_c)_{\mu'\nu'}\, U^{-1}(a,b;c)_{\nu'\nu}
  = (R^{ab}_c)_{\mu\nu},$$
modulo vertex gauge transformations
$$U(a,b;c)_{\mu\nu} \sim \theta(a)\,\theta(b)\,\theta(c)^{-1}\,U(a,b;c)_{\mu\nu}.$$

1. **Gauge Invariance & Trivial Solutions**:
   Over any commutative ring `K`, the identity transformation $U_{\mathrm{id}}(a,b;c)_{\mu\nu} = \delta_{\mu\nu}$
   satisfies both equations, and the set of solutions is closed under every unit-valued gauge
   transformation $\theta : L \to K^\times$ (in particular, every pure-gauge transformation
   $U_\theta(a,b;c)_{\mu\nu} = \theta(a)\theta(b)\theta(c)^{-1}\delta_{\mu\nu}$ is a solution).

2. **Exact Reduction & Uniqueness in the Pointed $\mathbb{Z}_2$ Case (No Nontrivial Solutions)**:
   For a pointed abelian group fusion ring ($N_{ab}^c = 1$ for $c = a + b$), the $F$- and
   $R$-invariance equations reduce to the **symmetric 2-cocycle** equations
   $U(a,b)U(a+b,c) = U(b,c)U(a,b+c)$ and $U(b,a) = U(a,b)$, and gauge equivalence reduces to
   differing by a **2-coboundary**. For $A = \mathbb{Z}_2$ over any 2-divisible abelian
   coefficient group $G$ (modeling $U(1)$ or $\mathbb{C}^\times$), **every** symmetric 2-cocycle
   is a coboundary — hence no nontrivial solutions exist.

3. **Non-Scalar Obstruction Criterion**:
   For any fusion datum over a commutative ring `K`, if a solution `U` has a fusion channel
   `(a, b; c)` with two basis indices $\mu_1, \mu_2$ such that
   $U(a,b;c)_{\mu_1\mu_1} \ne U(a,b;c)_{\mu_2\mu_2}$, then `U` is **not** gauge-equivalent
   to the trivial solution for any gauge $\theta : L \to K^\times$.

4. **Concrete Non-Degenerate Positive & Negative Witnesses**:
   - *(Positive)* A concrete multiplicity-2 braided fusion datum over $\mathbb{Z}$ (with orthogonal /
     unitary vertex matrices $U^\top U = I$) admitting a **nontrivial** unitary solution
     ($U(x,x;0) = \mathrm{diag}(1, -1)$) that preserves all $F$- and $R$-symbols yet is strictly
     **not** gauge-equivalent to any trivial solution.
   - *(Negative)* A concrete 2-divisible abelian coefficient group $G$ (modeling dyadic phases)
     where every pointed $\mathbb{Z}_2$ solution is strictly pure gauge.
-/

namespace OMA.S_mo_499319

/-- Minimal commutative ring structure (zero external dependencies). -/
structure CommRingData where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  add_comm : ∀ x y, add x y = add y x
  add_left_neg : ∀ x, add (neg x) x = zero
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x
  mul_comm : ∀ x y, mul x y = mul y x
  left_distrib : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  right_distrib : ∀ x y z, mul (add x y) z = add (mul x z) (mul y z)
  zero_mul : ∀ x, mul zero x = zero
  mul_zero : ∀ x, mul x zero = zero

/-- An invertible element (unit) in `K`. -/
structure RingUnit (K : CommRingData) where
  val : K.Carrier
  inv : K.Carrier
  mul_inv : K.mul val inv = K.one
  inv_mul : K.mul inv val = K.one

/-- Finite sum over `Fin n` in `K`. -/
def finSum (K : CommRingData) : {n : Nat} → (Fin n → K.Carrier) → K.Carrier
  | 0, _ => K.zero
  | _ + 1, f => K.add (finSum K (fun i => f i.castSucc)) (f (Fin.last _))

/-- Kronecker delta on `Fin n` in `K`. -/
def kDelta (K : CommRingData) {n : Nat} (i j : Fin n) : K.Carrier :=
  if i.val == j.val then K.one else K.zero

/-- Braided fusion data: label set `L`, fusion multiplicities `N a b c`, `F`-symbols,
    and `R`-symbols with entries in `K`. -/
structure FusionFRData (K : CommRingData) where
  L : Type
  N : L → L → L → Nat
  F : (a b c d e f : L) →
      Fin (N a b e) → Fin (N e c d) → Fin (N b c f) → Fin (N a f d) → K.Carrier
  R : (a b c : L) → Fin (N b a c) → Fin (N a b c) → K.Carrier

/-- An invertible vertex basis transformation `U(a, b; c)` with explicit matrix inverse `Uinv`. -/
structure VertexTrans {K : CommRingData} (D : FusionFRData K) where
  mat : (a b c : D.L) → Fin (D.N a b c) → Fin (D.N a b c) → K.Carrier
  inv : (a b c : D.L) → Fin (D.N a b c) → Fin (D.N a b c) → K.Carrier
  mul_inv : ∀ a b c (μ ν : Fin (D.N a b c)),
    finSum K (fun κ => K.mul (mat a b c μ κ) (inv a b c κ ν)) = kDelta K μ ν
  inv_mul : ∀ a b c (μ ν : Fin (D.N a b c)),
    finSum K (fun κ => K.mul (inv a b c μ κ) (mat a b c κ ν)) = kDelta K μ ν

/-- Orthogonality / unitarity over a real ring (`U⁻¹ = Uᵀ`). -/
def VertexTrans.IsOrthogonal {K : CommRingData} {D : FusionFRData K} (U : VertexTrans D) : Prop :=
  ∀ a b c (μ ν : Fin (D.N a b c)), U.inv a b c μ ν = U.mat a b c ν μ

/-- The $F$-symbol invariance equation for a vertex basis transformation `U`. -/
def PreservesF {K : CommRingData} {D : FusionFRData K} (U : VertexTrans D) : Prop :=
  ∀ (a b c d e f : D.L)
    (μ : Fin (D.N a b e)) (ν : Fin (D.N e c d))
    (ρ : Fin (D.N b c f)) (σ : Fin (D.N a f d)),
    finSum K (fun μ' =>
      finSum K (fun ν' =>
        finSum K (fun ρ' =>
          finSum K (fun σ' =>
            K.mul (U.mat a b e μ μ')
              (K.mul (U.mat e c d ν ν')
                (K.mul (D.F a b c d e f μ' ν' ρ' σ')
                  (K.mul (U.inv b c f ρ' ρ) (U.inv a f d σ' σ)))))))) =
    D.F a b c d e f μ ν ρ σ

/-- The $R$-symbol invariance equation for a vertex basis transformation `U`. -/
def PreservesR {K : CommRingData} {D : FusionFRData K} (U : VertexTrans D) : Prop :=
  ∀ (a b c : D.L) (μ : Fin (D.N b a c)) (ν : Fin (D.N a b c)),
    finSum K (fun μ' =>
      finSum K (fun ν' =>
        K.mul (U.mat b a c μ μ')
          (K.mul (D.R a b c μ' ν') (U.inv a b c ν' ν)))) =
    D.R a b c μ ν

/-- A gauge function `θ : L → Kˣ` assigning a unit scalar to each simple object label. -/
abbrev Gauge (K : CommRingData) (L : Type) := L → RingUnit K

/-- Gauge scalar `θ(a) * θ(b) * θ(c)⁻¹`. -/
def gaugeFactor {K : CommRingData} {L : Type} (θ : Gauge K L) (a b c : L) : K.Carrier :=
  K.mul (K.mul (θ a).val (θ b).val) (θ c).inv

/-- Inverse gauge scalar `θ(a)⁻¹ * θ(b)⁻¹ * θ(c)`. -/
def gaugeFactorInv {K : CommRingData} {L : Type} (θ : Gauge K L) (a b c : L) : K.Carrier :=
  K.mul (K.mul (θ a).inv (θ b).inv) (θ c).val

/-- Action of a gauge `θ` on a vertex basis transformation `U`:
    `(θ · U)(a, b; c)_{μν} = θ(a) θ(b) θ(c)⁻¹ U(a, b; c)_{μν}`. -/
def gaugeAct {K : CommRingData} {D : FusionFRData K} (θ : Gauge K D.L) (U : VertexTrans D) :
    VertexTrans D where
  mat a b c μ ν := K.mul (gaugeFactor θ a b c) (U.mat a b c μ ν)
  inv a b c μ ν := K.mul (gaugeFactorInv θ a b c) (U.inv a b c μ ν)
  mul_inv a b c μ ν := by
    have mul_lc : ∀ x y z, K.mul x (K.mul y z) = K.mul y (K.mul x z) := fun x y z => by
      rw [← K.mul_assoc, K.mul_comm x y, K.mul_assoc]
    have hFactor : K.mul (gaugeFactor θ a b c) (gaugeFactorInv θ a b c) = K.one := by
      dsimp only [gaugeFactor, gaugeFactorInv]
      calc
        K.mul (K.mul (K.mul (θ a).val (θ b).val) (θ c).inv)
              (K.mul (K.mul (θ a).inv (θ b).inv) (θ c).val)
            = K.mul (K.mul (θ a).val (θ a).inv)
                    (K.mul (K.mul (θ b).val (θ b).inv) (K.mul (θ c).inv (θ c).val)) := by
              simp only [K.mul_assoc]
              rw [mul_lc (θ b).val (θ c).inv, mul_lc (θ b).val (θ a).inv, mul_lc (θ c).inv (θ a).inv]
              rw [mul_lc (θ c).inv (θ b).val, mul_lc (θ c).inv (θ b).inv]
        _ = K.one := by
              rw [(θ a).mul_inv, (θ b).mul_inv, (θ c).inv_mul, K.one_mul, K.one_mul]
    have hSum : ∀ {n : Nat} (s : K.Carrier) (g : Fin n → K.Carrier),
        finSum K (fun i => K.mul s (g i)) = K.mul s (finSum K g) := by
      intro n s g
      induction n with
      | zero => exact (K.mul_zero s).symm
      | succ m ih =>
        dsimp only [finSum]
        rw [ih, K.left_distrib]
    have hTerm : ∀ κ : Fin (D.N a b c),
        K.mul (K.mul (gaugeFactor θ a b c) (U.mat a b c μ κ))
              (K.mul (gaugeFactorInv θ a b c) (U.inv a b c κ ν)) =
        K.mul (K.mul (gaugeFactor θ a b c) (gaugeFactorInv θ a b c))
              (K.mul (U.mat a b c μ κ) (U.inv a b c κ ν)) := by
      intro κ
      rw [K.mul_assoc, mul_lc (U.mat a b c μ κ) (gaugeFactorInv θ a b c), ← K.mul_assoc]
    have hEq : (fun κ => K.mul (K.mul (gaugeFactor θ a b c) (U.mat a b c μ κ))
                               (K.mul (gaugeFactorInv θ a b c) (U.inv a b c κ ν))) =
               (fun κ => K.mul (K.mul (gaugeFactor θ a b c) (gaugeFactorInv θ a b c))
                               (K.mul (U.mat a b c μ κ) (U.inv a b c κ ν))) :=
      funext hTerm
    rw [hEq, hSum, hFactor, K.one_mul]
    exact U.mul_inv a b c μ ν
  inv_mul a b c μ ν := by
    have mul_lc : ∀ x y z, K.mul x (K.mul y z) = K.mul y (K.mul x z) := fun x y z => by
      rw [← K.mul_assoc, K.mul_comm x y, K.mul_assoc]
    have hFactor : K.mul (gaugeFactorInv θ a b c) (gaugeFactor θ a b c) = K.one := by
      dsimp only [gaugeFactor, gaugeFactorInv]
      calc
        K.mul (K.mul (K.mul (θ a).inv (θ b).inv) (θ c).val)
              (K.mul (K.mul (θ a).val (θ b).val) (θ c).inv)
            = K.mul (K.mul (θ a).inv (θ a).val)
                    (K.mul (K.mul (θ b).inv (θ b).val) (K.mul (θ c).val (θ c).inv)) := by
              simp only [K.mul_assoc]
              rw [mul_lc (θ b).inv (θ c).val, mul_lc (θ b).inv (θ a).val, mul_lc (θ c).val (θ a).val]
              rw [mul_lc (θ c).val (θ b).inv, mul_lc (θ c).val (θ b).val]
        _ = K.one := by
              rw [(θ a).inv_mul, (θ b).inv_mul, (θ c).mul_inv, K.one_mul, K.one_mul]
    have hSum : ∀ {n : Nat} (s : K.Carrier) (g : Fin n → K.Carrier),
        finSum K (fun i => K.mul s (g i)) = K.mul s (finSum K g) := by
      intro n s g
      induction n with
      | zero => exact (K.mul_zero s).symm
      | succ m ih =>
        dsimp only [finSum]
        rw [ih, K.left_distrib]
    have hTerm : ∀ κ : Fin (D.N a b c),
        K.mul (K.mul (gaugeFactorInv θ a b c) (U.inv a b c μ κ))
              (K.mul (gaugeFactor θ a b c) (U.mat a b c κ ν)) =
        K.mul (K.mul (gaugeFactorInv θ a b c) (gaugeFactor θ a b c))
              (K.mul (U.inv a b c μ κ) (U.mat a b c κ ν)) := by
      intro κ
      rw [K.mul_assoc, mul_lc (U.inv a b c μ κ) (gaugeFactor θ a b c), ← K.mul_assoc]
    have hEq : (fun κ => K.mul (K.mul (gaugeFactorInv θ a b c) (U.inv a b c μ κ))
                               (K.mul (gaugeFactor θ a b c) (U.mat a b c κ ν))) =
               (fun κ => K.mul (K.mul (gaugeFactorInv θ a b c) (gaugeFactor θ a b c))
                               (K.mul (U.inv a b c μ κ) (U.mat a b c κ ν))) :=
      funext hTerm
    rw [hEq, hSum, hFactor, K.one_mul]
    exact U.inv_mul a b c μ ν

/-- Gauge equivalence: `U ~ V` iff there exists `θ : Gauge K D.L` with `U = θ · V`. -/
def GaugeEquiv {K : CommRingData} {D : FusionFRData K} (U V : VertexTrans D) : Prop :=
  ∃ θ : Gauge K D.L,
    ∀ a b c (μ ν : Fin (D.N a b c)),
      U.mat a b c μ ν = K.mul (gaugeFactor θ a b c) (V.mat a b c μ ν)

/-- A vertex basis transformation is pure-gauge (trivial) if it is of the form
    `U(a, b; c)_{μν} = θ(a) θ(b) θ(c)⁻¹ δ_{μν}`. -/
def IsTrivialGauge {K : CommRingData} {D : FusionFRData K} (U : VertexTrans D) : Prop :=
  ∃ θ : Gauge K D.L,
    ∀ a b c (μ ν : Fin (D.N a b c)),
      U.mat a b c μ ν = K.mul (gaugeFactor θ a b c) (kDelta K μ ν)

/-- Additive abelian group structure (for pointed $\mathbb{Z}_2$ cocycles, modeling
    phases such as $U(1)$ or $\mathbb{C}^\times$ additively). -/
structure AbGroupData where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  add_comm : ∀ x y, add x y = add y x
  add_left_neg : ∀ x, add (neg x) x = zero

/-- Symmetric 2-cocycle on $\mathbb{Z}_2 = \mathrm{Bool}$ (with XOR) into an abelian group `G`:
    the pointed reduction of the $F$- and $R$-invariance equations. -/
def IsSym2CocycleZ2 (G : AbGroupData) (u : Bool → Bool → G.Carrier) : Prop :=
  (∀ a b c : Bool,
    G.add (u a b) (u (xor a b) c) = G.add (u b c) (u a (xor b c))) ∧
  (∀ a b : Bool, u b a = u a b)

/-- A 2-coboundary on $\mathbb{Z}_2$ into `G`: `u(a, b) = θ(a) + θ(b) - θ(a ⊕ b)`. -/
def Is2CoboundaryZ2 (G : AbGroupData) (u : Bool → Bool → G.Carrier) : Prop :=
  ∃ θ : Bool → G.Carrier,
    ∀ a b : Bool, u a b = G.add (G.add (θ a) (θ b)) (G.neg (θ (xor a b)))

/-- Standard integer commutative ring `ℤ` for the concrete multiplicity-2 braided fusion datum. -/
def intRing : CommRingData where
  Carrier := Int
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_comm := Int.add_comm
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  mul_comm := Int.mul_comm
  left_distrib := Int.mul_add
  right_distrib := Int.add_mul
  zero_mul := Int.zero_mul
  mul_zero := Int.mul_zero

/-- Concrete non-degenerate $\mathbb{Z}_2$-graded multiplicity-2 braided fusion datum over `ℤ`:
    fusion multiplicities `N false false false = 1`, `N false true true = 1`,
    `N true false true = 1`, `N true true false = 2` (and `0` elsewhere), with non-zero
    unitary/identity $F$-matrices and $R$-matrices on every admissible channel. -/
def z2Mult2Data : FusionFRData intRing where
  L := Bool
  N a b c := if xor a b == c then (if a && b then 2 else 1) else 0
  F _ _ _ _ _ _ μ ν ρ σ := if μ.val + ν.val == ρ.val + σ.val then (1 : Int) else (0 : Int)
  R _ _ _ μ ν := if μ.val == ν.val then (1 : Int) else (0 : Int)

/--
Main theorem for MathOverflow 499319 (Nontrivial vertex basis transformations preserving
$F$- and $R$-symbols):

1. **Gauge Invariance & Trivial Solutions**:
   For every commutative ring `K`, fusion datum `D`, solution `U` preserving both `F` and `R`,
   and gauge `θ : Gauge K D.L`, the gauge-transformed `gaugeAct θ U` also preserves both `F` and `R`;
   moreover, every pure-gauge transformation `U` (`IsTrivialGauge U`) preserves both `F` and `R`.

2. **Pointed $\mathbb{Z}_2$ Uniqueness (No Nontrivial Solutions over 2-Divisible Phases)**:
   For any 2-divisible abelian group `G` (`∀ g, ∃ h, G.add h h = g`, modeling $U(1)$ or
   $\mathbb{C}^\times$), every symmetric 2-cocycle $u : \mathbb{Z}_2 \times \mathbb{Z}_2 \to G$
   is a 2-coboundary (`Is2CoboundaryZ2 G u`).

3. **Non-Scalar Obstruction to Triviality**:
   For any commutative ring `K`, fusion datum `D`, and vertex transformation `U`, if there exists
   a fusion channel `(a, b; c)` with indices `μ1, μ2` such that `U.mat a b c μ1 μ1 ≠ U.mat a b c μ2 μ2`,
   then `¬ IsTrivialGauge U`.

4. **Concrete Non-Degenerate Positive & Negative Witnesses**:
   - *(Positive)* For the concrete non-degenerate multiplicity-2 braided fusion datum
     `z2Mult2Data` over `intRing` (with non-zero identity $F$- and $R$-matrices), there exists
     an orthogonal/unitary vertex transformation `U : VertexTrans z2Mult2Data` such that
     `U.IsOrthogonal ∧ PreservesF U ∧ PreservesR U ∧ ¬ IsTrivialGauge U`.
   - *(Negative)* There exists a non-trivial 2-divisible abelian group `G` (with `g1 ≠ g2`)
     for which every symmetric 2-cocycle on $\mathbb{Z}_2$ is a 2-coboundary.
-/
theorem main :
    (∀ (K : CommRingData) (D : FusionFRData K) (U : VertexTrans D),
      (PreservesF U ∧ PreservesR U →
        ∀ θ : Gauge K D.L, PreservesF (gaugeAct θ U) ∧ PreservesR (gaugeAct θ U)) ∧
      (IsTrivialGauge U → PreservesF U ∧ PreservesR U)) ∧
    (∀ (G : AbGroupData),
      (∀ g : G.Carrier, ∃ h : G.Carrier, G.add h h = g) →
      ∀ u : Bool → Bool → G.Carrier, IsSym2CocycleZ2 G u → Is2CoboundaryZ2 G u) ∧
    (∀ (K : CommRingData) (D : FusionFRData K) (U : VertexTrans D)
        (a b c : D.L) (μ1 μ2 : Fin (D.N a b c)),
      U.mat a b c μ1 μ1 ≠ U.mat a b c μ2 μ2 → ¬ IsTrivialGauge U) ∧
    ((∃ U : VertexTrans z2Mult2Data,
        U.IsOrthogonal ∧ PreservesF U ∧ PreservesR U ∧ ¬ IsTrivialGauge U) ∧
     (∃ (G : AbGroupData) (g1 g2 : G.Carrier),
        g1 ≠ g2 ∧
        (∀ g : G.Carrier, ∃ h : G.Carrier, G.add h h = g) ∧
        (∀ u : Bool → Bool → G.Carrier, IsSym2CocycleZ2 G u → Is2CoboundaryZ2 G u))) := by
  sorry

end OMA.S_mo_499319
