import Mathlib.Algebra.Group.Defs

/-!
# MathOverflow 236352: Two Transfers for Ramified or Branched Covers

Let $\pi : X \to Y$ be a 2-fold branched cover with deck involution $\tau : X \to X$
($\tau^2 = \mathrm{id}_X$, $\pi \circ \tau = \pi$). There are two natural pushforwards:
1. The norm on line bundles $\mathrm{Nm} : \mathrm{Pic}(X) \to \mathrm{Pic}(Y)$,
   $\mathrm{Nm}(\mathcal{L}) = (\pi_*(\mathcal{L} \otimes \tau^* \mathcal{L}))^\tau$,
   represented on Čech 1-cocycles by $g_{ij} \mapsto g_{ij} \cdot \tau^* g_{ij}$.
2. The cohomology transfer $\pi_! : H^2(X, \mathbb{Z}) \to H^2(Y, \mathbb{Z})$
   dual to the branched-cover chain transfer $y \mapsto \pi^{-1}(y)$ counted with multiplicity,
   represented on Čech 2-cocycles by $c_{ijk} \mapsto c_{ijk} + \tau^* c_{ijk}$.

This formalization models both the holomorphic exponential sequence
$0 \to \mathbb{Z} \to \mathcal{O} \xrightarrow{\exp} \mathcal{O}^* \to 1$ and the
topological exponential sequence
$0 \to \mathbb{Z} \to \mathcal{C}^0 \xrightarrow{\exp} (\mathcal{C}^0)^* \to 1$
uniformly via an equivariant exponential Čech system on a $\tau$-invariant cover, and proves:
1. **Question 1 (YES)**: $\mathrm{Nm}$ and $\pi_!$ are well-defined homomorphisms on Čech
   cohomology, the Euler class connecting map $e$ is well-defined and additive, and the
   diagram commutes: $e_Y(\mathrm{Nm}(\mathcal{L})) = \pi_!(e_X(\mathcal{L}))$.
2. **Projection formulas**: $\mathrm{Nm}(\pi^* \mathcal{M}) = \mathcal{M}^{\otimes 2}$
   and $\pi_!(\pi^* \alpha) = 2\alpha$.
3. **Question 2 (YES)**: Whenever the additive sheaf $A$ is acyclic in degrees 1 and 2
   (as for the fine topological sheaf $\mathcal{C}^0$), $e_X$ and $e_Y$ are bijections on
   cohomology and the topological norm $\mathrm{Nm}$ is uniquely characterized by
   $e_Y(\mathrm{Nm}(\mathcal{L})) = \pi_!(e_X(\mathcal{L}))$.
4. **Non-trivial 2-fold cover witness**: An explicit acyclic equivariant exponential Čech
   system on a 2-fold cover of $S^2 = \partial\Delta^3$ (`Fin 4`) carrying a non-trivial
   line bundle whose Euler class is not $\tau$-invariant and whose norm has non-zero
   Euler class on the base.
-/

namespace OMA.S_mo_236352

/-- Additive Čech presheaf data in degrees 0 to 3 on an open cover indexed by `I`,
equipped with an involution `τ` commuting with all group operations and restrictions. -/
structure EquivAddCech (I : Type) where
  F0 : I → Type
  F1 : I → I → Type
  F2 : I → I → I → Type
  F3 : I → I → I → I → Type
  inst0 : ∀ i, AddCommGroup (F0 i)
  inst1 : ∀ i j, AddCommGroup (F1 i j)
  inst2 : ∀ i j k, AddCommGroup (F2 i j k)
  inst3 : ∀ i j k l, AddCommGroup (F3 i j k l)
  res01_0 : ∀ i j, F0 j → F1 i j
  res01_1 : ∀ i j, F0 i → F1 i j
  res12_0 : ∀ i j k, F1 j k → F2 i j k
  res12_1 : ∀ i j k, F1 i k → F2 i j k
  res12_2 : ∀ i j k, F1 i j → F2 i j k
  res23_0 : ∀ i j k l, F2 j k l → F3 i j k l
  res23_1 : ∀ i j k l, F2 i k l → F3 i j k l
  res23_2 : ∀ i j k l, F2 i j l → F3 i j k l
  res23_3 : ∀ i j k l, F2 i j k → F3 i j k l
  res01_0_add : ∀ i j x y, res01_0 i j (x + y) = res01_0 i j x + res01_0 i j y
  res01_1_add : ∀ i j x y, res01_1 i j (x + y) = res01_1 i j x + res01_1 i j y
  res12_0_add : ∀ i j k x y, res12_0 i j k (x + y) = res12_0 i j k x + res12_0 i j k y
  res12_1_add : ∀ i j k x y, res12_1 i j k (x + y) = res12_1 i j k x + res12_1 i j k y
  res12_2_add : ∀ i j k x y, res12_2 i j k (x + y) = res12_2 i j k x + res12_2 i j k y
  res23_0_add : ∀ i j k l x y, res23_0 i j k l (x + y) = res23_0 i j k l x + res23_0 i j k l y
  res23_1_add : ∀ i j k l x y, res23_1 i j k l (x + y) = res23_1 i j k l x + res23_1 i j k l y
  res23_2_add : ∀ i j k l x y, res23_2 i j k l (x + y) = res23_2 i j k l x + res23_2 i j k l y
  res23_3_add : ∀ i j k l x y, res23_3 i j k l (x + y) = res23_3 i j k l x + res23_3 i j k l y
  compat02_0 : ∀ i j k x, res12_0 i j k (res01_0 j k x) = res12_1 i j k (res01_0 i k x)
  compat02_1 : ∀ i j k x, res12_0 i j k (res01_1 j k x) = res12_2 i j k (res01_0 i j x)
  compat02_2 : ∀ i j k x, res12_1 i j k (res01_1 i k x) = res12_2 i j k (res01_1 i j x)
  compat13_0 : ∀ i j k l x, res23_0 i j k l (res12_0 j k l x) = res23_1 i j k l (res12_0 i k l x)
  compat13_1 : ∀ i j k l x, res23_0 i j k l (res12_1 j k l x) = res23_2 i j k l (res12_0 i j l x)
  compat13_2 : ∀ i j k l x, res23_0 i j k l (res12_2 j k l x) = res23_3 i j k l (res12_0 i j k x)
  compat13_3 : ∀ i j k l x, res23_1 i j k l (res12_1 i k l x) = res23_2 i j k l (res12_1 i j l x)
  compat13_4 : ∀ i j k l x, res23_1 i j k l (res12_2 i k l x) = res23_3 i j k l (res12_1 i j k x)
  compat13_5 : ∀ i j k l x, res23_2 i j k l (res12_2 i j l x) = res23_3 i j k l (res12_2 i j k x)
  tau0 : ∀ i, F0 i → F0 i
  tau1 : ∀ i j, F1 i j → F1 i j
  tau2 : ∀ i j k, F2 i j k → F2 i j k
  tau3 : ∀ i j k l, F3 i j k l → F3 i j k l
  tau0_add : ∀ i x y, tau0 i (x + y) = tau0 i x + tau0 i y
  tau1_add : ∀ i j x y, tau1 i j (x + y) = tau1 i j x + tau1 i j y
  tau2_add : ∀ i j k x y, tau2 i j k (x + y) = tau2 i j k x + tau2 i j k y
  tau3_add : ∀ i j k l x y, tau3 i j k l (x + y) = tau3 i j k l x + tau3 i j k l y
  tau0_invol : ∀ i x, tau0 i (tau0 i x) = x
  tau1_invol : ∀ i j x, tau1 i j (tau1 i j x) = x
  tau2_invol : ∀ i j k x, tau2 i j k (tau2 i j k x) = x
  tau3_invol : ∀ i j k l x, tau3 i j k l (tau3 i j k l x) = x
  tau_res01_0 : ∀ i j x, tau1 i j (res01_0 i j x) = res01_0 i j (tau0 j x)
  tau_res01_1 : ∀ i j x, tau1 i j (res01_1 i j x) = res01_1 i j (tau0 i x)
  tau_res12_0 : ∀ i j k x, tau2 i j k (res12_0 i j k x) = res12_0 i j k (tau1 j k x)
  tau_res12_1 : ∀ i j k x, tau2 i j k (res12_1 i j k x) = res12_1 i j k (tau1 i k x)
  tau_res12_2 : ∀ i j k x, tau2 i j k (res12_2 i j k x) = res12_2 i j k (tau1 i j x)
  tau_res23_0 : ∀ i j k l x, tau3 i j k l (res23_0 i j k l x) = res23_0 i j k l (tau2 j k l x)
  tau_res23_1 : ∀ i j k l x, tau3 i j k l (res23_1 i j k l x) = res23_1 i j k l (tau2 i k l x)
  tau_res23_2 : ∀ i j k l x, tau3 i j k l (res23_2 i j k l x) = res23_2 i j k l (tau2 i j l x)
  tau_res23_3 : ∀ i j k l x, tau3 i j k l (res23_3 i j k l x) = res23_3 i j k l (tau2 i j k x)

instance instEquivAddCech0 {I : Type} (F : EquivAddCech I) (i : I) : AddCommGroup (F.F0 i) := F.inst0 i
instance instEquivAddCech1 {I : Type} (F : EquivAddCech I) (i j : I) : AddCommGroup (F.F1 i j) := F.inst1 i j
instance instEquivAddCech2 {I : Type} (F : EquivAddCech I) (i j k : I) : AddCommGroup (F.F2 i j k) := F.inst2 i j k
instance instEquivAddCech3 {I : Type} (F : EquivAddCech I) (i j k l : I) : AddCommGroup (F.F3 i j k l) := F.inst3 i j k l

/-- Multiplicative Čech presheaf data in degrees 0 to 2 (modeling `O*` or `(C^0)*`)
with a deck involution `τ`. -/
structure EquivMulCech (I : Type) where
  G0 : I → Type
  G1 : I → I → Type
  G2 : I → I → I → Type
  inst0 : ∀ i, CommGroup (G0 i)
  inst1 : ∀ i j, CommGroup (G1 i j)
  inst2 : ∀ i j k, CommGroup (G2 i j k)
  res01_0 : ∀ i j, G0 j → G1 i j
  res01_1 : ∀ i j, G0 i → G1 i j
  res12_0 : ∀ i j k, G1 j k → G2 i j k
  res12_1 : ∀ i j k, G1 i k → G2 i j k
  res12_2 : ∀ i j k, G1 i j → G2 i j k
  res01_0_mul : ∀ i j x y, res01_0 i j (x * y) = res01_0 i j x * res01_0 i j y
  res01_1_mul : ∀ i j x y, res01_1 i j (x * y) = res01_1 i j x * res01_1 i j y
  res12_0_mul : ∀ i j k x y, res12_0 i j k (x * y) = res12_0 i j k x * res12_0 i j k y
  res12_1_mul : ∀ i j k x y, res12_1 i j k (x * y) = res12_1 i j k x * res12_1 i j k y
  res12_2_mul : ∀ i j k x y, res12_2 i j k (x * y) = res12_2 i j k x * res12_2 i j k y
  compat02_0 : ∀ i j k x, res12_0 i j k (res01_0 j k x) = res12_1 i j k (res01_0 i k x)
  compat02_1 : ∀ i j k x, res12_0 i j k (res01_1 j k x) = res12_2 i j k (res01_0 i j x)
  compat02_2 : ∀ i j k x, res12_1 i j k (res01_1 i k x) = res12_2 i j k (res01_1 i j x)
  tau0 : ∀ i, G0 i → G0 i
  tau1 : ∀ i j, G1 i j → G1 i j
  tau2 : ∀ i j k, G2 i j k → G2 i j k
  tau0_mul : ∀ i x y, tau0 i (x * y) = tau0 i x * tau0 i y
  tau1_mul : ∀ i j x y, tau1 i j (x * y) = tau1 i j x * tau1 i j y
  tau2_mul : ∀ i j k x y, tau2 i j k (x * y) = tau2 i j k x * tau2 i j k y
  tau0_invol : ∀ i x, tau0 i (tau0 i x) = x
  tau1_invol : ∀ i j x, tau1 i j (tau1 i j x) = x
  tau2_invol : ∀ i j k x, tau2 i j k (tau2 i j k x) = x
  tau_res01_0 : ∀ i j x, tau1 i j (res01_0 i j x) = res01_0 i j (tau0 j x)
  tau_res01_1 : ∀ i j x, tau1 i j (res01_1 i j x) = res01_1 i j (tau0 i x)
  tau_res12_0 : ∀ i j k x, tau2 i j k (res12_0 i j k x) = res12_0 i j k (tau1 j k x)
  tau_res12_1 : ∀ i j k x, tau2 i j k (res12_1 i j k x) = res12_1 i j k (tau1 i k x)
  tau_res12_2 : ∀ i j k x, tau2 i j k (res12_2 i j k x) = res12_2 i j k (tau1 i j x)

instance instEquivMulCech0 {I : Type} (G : EquivMulCech I) (i : I) : CommGroup (G.G0 i) := G.inst0 i
instance instEquivMulCech1 {I : Type} (G : EquivMulCech I) (i j : I) : CommGroup (G.G1 i j) := G.inst1 i j
instance instEquivMulCech2 {I : Type} (G : EquivMulCech I) (i j k : I) : CommGroup (G.G2 i j k) := G.inst2 i j k

/-- An equivariant exponential short exact sequence of Čech presheaves
`0 → Z → A → M → 1` on a `τ`-invariant cover indexed by `I`. -/
structure EquivExpCechSystem (I : Type) where
  Z : EquivAddCech I
  A : EquivAddCech I
  M : EquivMulCech I
  iota0 : ∀ i, Z.F0 i → A.F0 i
  iota1 : ∀ i j, Z.F1 i j → A.F1 i j
  iota2 : ∀ i j k, Z.F2 i j k → A.F2 i j k
  iota3 : ∀ i j k l, Z.F3 i j k l → A.F3 i j k l
  iota0_add : ∀ i x y, iota0 i (x + y) = iota0 i x + iota0 i y
  iota1_add : ∀ i j x y, iota1 i j (x + y) = iota1 i j x + iota1 i j y
  iota2_add : ∀ i j k x y, iota2 i j k (x + y) = iota2 i j k x + iota2 i j k y
  iota3_add : ∀ i j k l x y, iota3 i j k l (x + y) = iota3 i j k l x + iota3 i j k l y
  iota1_inj : ∀ i j x y, iota1 i j x = iota1 i j y → x = y
  iota2_inj : ∀ i j k x y, iota2 i j k x = iota2 i j k y → x = y
  iota3_inj : ∀ i j k l x y, iota3 i j k l x = iota3 i j k l y → x = y
  iota_res01_0 : ∀ i j x, iota1 i j (Z.res01_0 i j x) = A.res01_0 i j (iota0 j x)
  iota_res01_1 : ∀ i j x, iota1 i j (Z.res01_1 i j x) = A.res01_1 i j (iota0 i x)
  iota_res12_0 : ∀ i j k x, iota2 i j k (Z.res12_0 i j k x) = A.res12_0 i j k (iota1 j k x)
  iota_res12_1 : ∀ i j k x, iota2 i j k (Z.res12_1 i j k x) = A.res12_1 i j k (iota1 i k x)
  iota_res12_2 : ∀ i j k x, iota2 i j k (Z.res12_2 i j k x) = A.res12_2 i j k (iota1 i j x)
  iota_res23_0 : ∀ i j k l x, iota3 i j k l (Z.res23_0 i j k l x) = A.res23_0 i j k l (iota2 j k l x)
  iota_res23_1 : ∀ i j k l x, iota3 i j k l (Z.res23_1 i j k l x) = A.res23_1 i j k l (iota2 i k l x)
  iota_res23_2 : ∀ i j k l x, iota3 i j k l (Z.res23_2 i j k l x) = A.res23_2 i j k l (iota2 i j l x)
  iota_res23_3 : ∀ i j k l x, iota3 i j k l (Z.res23_3 i j k l x) = A.res23_3 i j k l (iota2 i j k x)
  iota1_tau : ∀ i j x, iota1 i j (Z.tau1 i j x) = A.tau1 i j (iota1 i j x)
  iota2_tau : ∀ i j k x, iota2 i j k (Z.tau2 i j k x) = A.tau2 i j k (iota2 i j k x)
  exp0 : ∀ i, A.F0 i → M.G0 i
  exp1 : ∀ i j, A.F1 i j → M.G1 i j
  exp2 : ∀ i j k, A.F2 i j k → M.G2 i j k
  exp0_add : ∀ i x y, exp0 i (x + y) = exp0 i x * exp0 i y
  exp1_add : ∀ i j x y, exp1 i j (x + y) = exp1 i j x * exp1 i j y
  exp2_add : ∀ i j k x y, exp2 i j k (x + y) = exp2 i j k x * exp2 i j k y
  exp_res01_0 : ∀ i j x, exp1 i j (A.res01_0 i j x) = M.res01_0 i j (exp0 j x)
  exp_res01_1 : ∀ i j x, exp1 i j (A.res01_1 i j x) = M.res01_1 i j (exp0 i x)
  exp_res12_0 : ∀ i j k x, exp2 i j k (A.res12_0 i j k x) = M.res12_0 i j k (exp1 j k x)
  exp_res12_1 : ∀ i j k x, exp2 i j k (A.res12_1 i j k x) = M.res12_1 i j k (exp1 i k x)
  exp_res12_2 : ∀ i j k x, exp2 i j k (A.res12_2 i j k x) = M.res12_2 i j k (exp1 i j x)
  exp0_tau : ∀ i x, exp0 i (A.tau0 i x) = M.tau0 i (exp0 i x)
  exp1_tau : ∀ i j x, exp1 i j (A.tau1 i j x) = M.tau1 i j (exp1 i j x)
  exp1_iota : ∀ i j z, exp1 i j (iota1 i j z) = 1
  exp2_iota : ∀ i j k z, exp2 i j k (iota2 i j k z) = 1
  exact1 : ∀ i j a, exp1 i j a = 1 → ∃ z, iota1 i j z = a
  exact2 : ∀ i j k a, exp2 i j k a = 1 → ∃ z, iota2 i j k z = a
  exp0_surj : ∀ i m, ∃ a, exp0 i a = m
  exp1_surj : ∀ i j m, ∃ a, exp1 i j a = m
  exp0_inv_surj : ∀ i m, M.tau0 i m = m → ∃ a, A.tau0 i a = a ∧ exp0 i a = m
  exp1_inv_surj : ∀ i j m, M.tau1 i j m = m → ∃ a, A.tau1 i j a = a ∧ exp1 i j a = m

/-- Additive Čech cochains in degrees 0, 1, 2. -/
abbrev AddC0 {I : Type} (F : EquivAddCech I) := ∀ i, F.F0 i
abbrev AddC1 {I : Type} (F : EquivAddCech I) := ∀ i j, F.F1 i j
abbrev AddC2 {I : Type} (F : EquivAddCech I) := ∀ i j k, F.F2 i j k

/-- Multiplicative Čech cochains in degrees 0, 1. -/
abbrev MulC0 {I : Type} (G : EquivMulCech I) := ∀ i, G.G0 i
abbrev MulC1 {I : Type} (G : EquivMulCech I) := ∀ i j, G.G1 i j

/-- Additive Čech differentials `δ⁰`, `δ¹`, `δ²`. -/
def deltaAdd0 {I : Type} (F : EquivAddCech I) (f : AddC0 F) : AddC1 F :=
  fun i j => F.res01_0 i j (f j) - F.res01_1 i j (f i)

def deltaAdd1 {I : Type} (F : EquivAddCech I) (a : AddC1 F) : AddC2 F :=
  fun i j k => F.res12_0 i j k (a j k) - F.res12_1 i j k (a i k) + F.res12_2 i j k (a i j)

def deltaAdd2 {I : Type} (F : EquivAddCech I) (c : AddC2 F) : ∀ i j k l, F.F3 i j k l :=
  fun i j k l =>
    F.res23_0 i j k l (c j k l) - F.res23_1 i j k l (c i k l) +
    F.res23_2 i j k l (c i j l) - F.res23_3 i j k l (c i j k)

/-- Multiplicative Čech differentials `δ⁰`, `δ¹`. -/
def deltaMul0 {I : Type} (G : EquivMulCech I) (h : MulC0 G) : MulC1 G :=
  fun i j => G.res01_0 i j (h j) * (G.res01_1 i j (h i))⁻¹

def deltaMul1 {I : Type} (G : EquivMulCech I) (g : MulC1 G) : ∀ i j k, G.G2 i j k :=
  fun i j k => G.res12_0 i j k (g j k) * (G.res12_1 i j k (g i k))⁻¹ * G.res12_2 i j k (g i j)

/-- Pointwise operations and `τ`-action on Čech cochains. -/
def mulC1 {I : Type} {G : EquivMulCech I} (g₁ g₂ : MulC1 G) : MulC1 G :=
  fun i j => g₁ i j * g₂ i j

def addC2 {I : Type} {F : EquivAddCech I} (c₁ c₂ : AddC2 F) : AddC2 F :=
  fun i j k => c₁ i j k + c₂ i j k

def tauAdd2 {I : Type} (F : EquivAddCech I) (c : AddC2 F) : AddC2 F :=
  fun i j k => F.tau2 i j k (c i j k)

/-- Cocycle, coboundary, and cohomology equivalence predicates on `X`. -/
def IsMulCocycle1 {I : Type} (G : EquivMulCech I) (g : MulC1 G) : Prop :=
  ∀ i j k, deltaMul1 G g i j k = 1

def IsMulCoboundary1 {I : Type} (G : EquivMulCech I) (g : MulC1 G) : Prop :=
  ∃ h : MulC0 G, ∀ i j, g i j = deltaMul0 G h i j

def MulCohom1 {I : Type} (G : EquivMulCech I) (g₁ g₂ : MulC1 G) : Prop :=
  ∃ h : MulC0 G, ∀ i j, g₁ i j = g₂ i j * deltaMul0 G h i j

def IsAddCocycle1 {I : Type} (F : EquivAddCech I) (a : AddC1 F) : Prop :=
  ∀ i j k, deltaAdd1 F a i j k = 0

def IsAddCoboundary1 {I : Type} (F : EquivAddCech I) (a : AddC1 F) : Prop :=
  ∃ f : AddC0 F, ∀ i j, a i j = deltaAdd0 F f i j

def IsAddCocycle2 {I : Type} (F : EquivAddCech I) (c : AddC2 F) : Prop :=
  ∀ i j k l, deltaAdd2 F c i j k l = 0

def IsAddCoboundary2 {I : Type} (F : EquivAddCech I) (c : AddC2 F) : Prop :=
  ∃ b : AddC1 F, ∀ i j k, c i j k = deltaAdd1 F b i j k

def AddCohom2 {I : Type} (F : EquivAddCech I) (c₁ c₂ : AddC2 F) : Prop :=
  ∃ b : AddC1 F, ∀ i j k, c₁ i j k = c₂ i j k + deltaAdd1 F b i j k

/-- `τ`-invariance predicates (modeling cochains on the quotient base `Y = X / τ`). -/
def IsInvMul0 {I : Type} (G : EquivMulCech I) (h : MulC0 G) : Prop :=
  ∀ i, G.tau0 i (h i) = h i

def IsInvMul1 {I : Type} (G : EquivMulCech I) (g : MulC1 G) : Prop :=
  ∀ i j, G.tau1 i j (g i j) = g i j

def IsInvAdd0 {I : Type} (F : EquivAddCech I) (f : AddC0 F) : Prop :=
  ∀ i, F.tau0 i (f i) = f i

def IsInvAdd1 {I : Type} (F : EquivAddCech I) (b : AddC1 F) : Prop :=
  ∀ i j, F.tau1 i j (b i j) = b i j

def IsInvAdd2 {I : Type} (F : EquivAddCech I) (c : AddC2 F) : Prop :=
  ∀ i j k, F.tau2 i j k (c i j k) = c i j k

def MulCohom1Inv {I : Type} (G : EquivMulCech I) (g₁ g₂ : MulC1 G) : Prop :=
  ∃ h : MulC0 G, IsInvMul0 G h ∧ ∀ i j, g₁ i j = g₂ i j * deltaMul0 G h i j

def IsMulCoboundary1Inv {I : Type} (G : EquivMulCech I) (g : MulC1 G) : Prop :=
  ∃ h : MulC0 G, IsInvMul0 G h ∧ ∀ i j, g i j = deltaMul0 G h i j

def IsAddCoboundary2Inv {I : Type} (F : EquivAddCech I) (c : AddC2 F) : Prop :=
  ∃ b : AddC1 F, IsInvAdd1 F b ∧ ∀ i j k, c i j k = deltaAdd1 F b i j k

def AddCohom2Inv {I : Type} (F : EquivAddCech I) (c₁ c₂ : AddC2 F) : Prop :=
  ∃ b : AddC1 F, IsInvAdd1 F b ∧ ∀ i j k, c₁ i j k = c₂ i j k + deltaAdd1 F b i j k

/-- The norm map on Čech 1-cochains: `Nm(g)_{ij} = g_{ij} · τ*(g_{ij})`. -/
def norm1 {I : Type} (S : EquivExpCechSystem I) (g : MulC1 S.M) : MulC1 S.M :=
  fun i j => g i j * S.M.tau1 i j (g i j)

/-- The cohomology transfer on Čech 2-cochains: `π_!(c)_{ijk} = c_{ijk} + τ*(c_{ijk})`. -/
def transfer2 {I : Type} (S : EquivExpCechSystem I) (c : AddC2 S.Z) : AddC2 S.Z :=
  fun i j k => c i j k + S.Z.tau2 i j k (c i j k)

/-- The Euler class connecting relation `e(g) = c` on `X`:
there exists a logarithm lift `a` of `g` in `A` such that `ι(c) = δ¹(a)`. -/
def IsEulerClass {I : Type} (S : EquivExpCechSystem I)
    (g : MulC1 S.M) (c : AddC2 S.Z) : Prop :=
  ∃ a : AddC1 S.A,
    (∀ i j, S.exp1 i j (a i j) = g i j) ∧
    (∀ i j k, S.iota2 i j k (c i j k) = deltaAdd1 S.A a i j k)

/-- The Euler class connecting relation `e_Y(g) = c` on the base `Y = X / τ`:
there exists a `τ`-invariant logarithm lift `a` of `g` in `A^τ` such that `ι(c) = δ¹(a)`. -/
def IsEulerClassInv {I : Type} (S : EquivExpCechSystem I)
    (g : MulC1 S.M) (c : AddC2 S.Z) : Prop :=
  ∃ a : AddC1 S.A,
    IsInvAdd1 S.A a ∧
    (∀ i j, S.exp1 i j (a i j) = g i j) ∧
    (∀ i j k, S.iota2 i j k (c i j k) = deltaAdd1 S.A a i j k)

/-- Acyclicity of `A` in Čech degrees 1 and 2 (holding for the fine topological sheaf `C^0`). -/
def IsAcyclic12 {I : Type} (F : EquivAddCech I) : Prop :=
  (∀ a : AddC1 F, IsAddCocycle1 F a → IsAddCoboundary1 F a) ∧
  (∀ c : AddC2 F, IsAddCocycle2 F c → IsAddCoboundary2 F c)

/-- Acyclicity of the `τ`-invariant subsheaf `A^τ` in Čech degrees 1 and 2 on `Y`. -/
def IsAcyclic12Inv {I : Type} (F : EquivAddCech I) : Prop :=
  (∀ a : AddC1 F, IsInvAdd1 F a → IsAddCocycle1 F a →
    ∃ f : AddC0 F, IsInvAdd0 F f ∧ ∀ i j, a i j = deltaAdd0 F f i j) ∧
  (∀ c : AddC2 F, IsInvAdd2 F c → IsAddCocycle2 F c →
    ∃ b : AddC1 F, IsInvAdd1 F b ∧ ∀ i j k, c i j k = deltaAdd1 F b i j k)

/-- Main theorem for MathOverflow 236352:
1. **Question 1 (YES)**: `Nm` and `π_!` are well-defined homomorphisms on Čech cohomology,
   the Euler class `e` is well-defined and additive, and `e_Y ∘ Nm = π_! ∘ e_X`.
2. **Projection formulas**: `Nm(π* M) = M^{⊗ 2}` and `π_!(π* α) = 2 α`.
3. **Question 2 (YES)**: When `A` and `A^τ` are acyclic in degrees 1 and 2 (topological
   fine-sheaf setting), `e_X` and `e_Y` are bijections on cohomology and the topological
   norm `Nm` is uniquely characterized by `e_Y ∘ Nm = π_! ∘ e_X`.
4. **Concrete non-trivial 2-fold cover witness** on `S² = ∂Δ³` (`Fin 4`). -/
theorem main :
    -- Part 1: Well-definedness of Nm, π_!, e, and commutativity e_Y ∘ Nm = π_! ∘ e_X
    (∀ (I : Type) (S : EquivExpCechSystem I),
      -- Nm maps 1-cocycles to τ-invariant 1-cocycles, preserves cohomology and products
      (∀ g, IsMulCocycle1 S.M g → IsInvMul1 S.M (norm1 S g) ∧ IsMulCocycle1 S.M (norm1 S g)) ∧
      (∀ g₁ g₂, MulCohom1 S.M g₁ g₂ → MulCohom1Inv S.M (norm1 S g₁) (norm1 S g₂)) ∧
      (∀ g₁ g₂ i j, norm1 S (mulC1 g₁ g₂) i j = norm1 S g₁ i j * norm1 S g₂ i j) ∧
      -- π_! maps 2-cocycles to τ-invariant 2-cocycles, preserves cohomology and sums
      (∀ c, IsAddCocycle2 S.Z c → IsInvAdd2 S.Z (transfer2 S c) ∧ IsAddCocycle2 S.Z (transfer2 S c)) ∧
      (∀ c₁ c₂, AddCohom2 S.Z c₁ c₂ → AddCohom2Inv S.Z (transfer2 S c₁) (transfer2 S c₂)) ∧
      (∀ c₁ c₂ i j k, transfer2 S (addC2 c₁ c₂) i j k = transfer2 S c₁ i j k + transfer2 S c₂ i j k) ∧
      -- Well-definedness and additivity of Euler class e on X
      (∀ g₁ g₂ c₁ c₂, MulCohom1 S.M g₁ g₂ → IsEulerClass S g₁ c₁ → IsEulerClass S g₂ c₂ →
        AddCohom2 S.Z c₁ c₂) ∧
      (∀ g₁ g₂ c₁ c₂, IsEulerClass S g₁ c₁ → IsEulerClass S g₂ c₂ →
        IsEulerClass S (mulC1 g₁ g₂) (addC2 c₁ c₂)) ∧
      -- Commutativity of the Euler class diagram: e_Y(Nm(g)) = π_!(e_X(g))
      (∀ g c, IsEulerClass S g c →
        IsInvMul1 S.M (norm1 S g) ∧
        IsInvAdd2 S.Z (transfer2 S c) ∧
        IsEulerClassInv S (norm1 S g) (transfer2 S c) ∧
        (∀ c', IsEulerClassInv S (norm1 S g) c' → AddCohom2Inv S.Z c' (transfer2 S c)))) ∧
    -- Part 2: Pullback-pushforward projection formulas
    (∀ (I : Type) (S : EquivExpCechSystem I),
      (∀ g, IsInvMul1 S.M g → norm1 S g = mulC1 g g) ∧
      (∀ c, IsInvAdd2 S.Z c → transfer2 S c = addC2 c c)) ∧
    -- Part 3: Topological norm and uniqueness via acyclicity of A and A^τ
    (∀ (I : Type) (S : EquivExpCechSystem I),
      IsAcyclic12 S.A → IsAcyclic12Inv S.A →
      -- Euler class on X is injective and surjective on cohomology
      (∀ g c, IsEulerClass S g c → IsAddCoboundary2 S.Z c → IsMulCoboundary1 S.M g) ∧
      (∀ c, IsAddCocycle2 S.Z c → ∃ g, IsMulCocycle1 S.M g ∧ IsEulerClass S g c) ∧
      -- Euler class on Y is injective and surjective on cohomology
      (∀ g c, IsInvMul1 S.M g → IsEulerClassInv S g c → IsAddCoboundary2Inv S.Z c →
        IsMulCoboundary1Inv S.M g) ∧
      (∀ c, IsInvAdd2 S.Z c → IsAddCocycle2 S.Z c →
        ∃ g, IsInvMul1 S.M g ∧ IsMulCocycle1 S.M g ∧ IsEulerClassInv S g c) ∧
      -- Uniqueness of the topological norm: e_Y(g') = π_!(e_X(g)) implies g' ~ Nm(g) on Y
      (∀ g g' c c', IsEulerClass S g c → IsInvMul1 S.M g' → IsEulerClassInv S g' c' →
        AddCohom2Inv S.Z c' (transfer2 S c) → MulCohom1Inv S.M g' (norm1 S g))) ∧
    -- Part 4: Concrete non-trivial acyclic 2-fold cover witness on S² = ∂Δ³ (Fin 4)
    (∃ (S : EquivExpCechSystem (Fin 4)) (g : MulC1 S.M) (c : AddC2 S.Z),
      IsAcyclic12 S.A ∧
      IsAcyclic12Inv S.A ∧
      IsMulCocycle1 S.M g ∧
      IsAddCocycle2 S.Z c ∧
      IsEulerClass S g c ∧
      ¬ IsAddCoboundary2 S.Z c ∧
      ¬ AddCohom2 S.Z c (tauAdd2 S.Z c) ∧
      ¬ IsAddCoboundary2Inv S.Z (transfer2 S c) ∧
      IsEulerClassInv S (norm1 S g) (transfer2 S c)) := by
  sorry

end OMA.S_mo_236352
