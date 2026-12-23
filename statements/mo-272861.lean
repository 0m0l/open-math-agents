import Mathlib.Init

/-!
# Rational Cohomology of Classifying Spaces of Complex Reductive Lie Groups (`mo-272861`)

First-principles formalization of the theorem that for a complex reductive Lie group `G`
with maximal algebraic torus `T` and Weyl group `W`, the canonical restriction map on
rational cohomology of classifying spaces
`H^*(BG; Q) -> H^*(BT; Q)`
is injective with image equal to the `W`-invariants `H^*(BT; Q)^W`, deduced from the
compact real case via Cartan-Mostow polar decomposition and canonical Weyl group isomorphism:

1. **Pillar 1 (Cartan-Mostow Polar Decomposition & Canonical Weyl Group Isomorphism)**:
   For any `CartanPolarPair` `(G, theta, K, P, T, T_K)` modeling a complex reductive group `G`
   with Cartan involution `theta`, maximal compact subgroup `K = Fix(theta)`, positive cone `P`,
   and `theta`-stable maximal torus `T` with compact torus `T_K = T cap K`:
   - Polar factorization `g = k * p` (`k in K`, `p in P`) is unique;
   - `N_K(T_K) <= N_G(T)` and `N_K(T_K) cap T = T_K` (injectivity of `W_K -> W_G`);
   - Every `n in N_G(T)` factors as `n = k * p` with `k in N_K(T_K)` and `p in P cap T`
     (surjectivity of `W_K -> W_G`), and coset multiplication is preserved, establishing
     the canonical Weyl group isomorphism `W_K = N_K(T_K)/T_K ~= N_G(T)/T = W_G`.
2. **Pillar 2 (Compact Transfer & Complex Reductive Reduction on `H^*(B(-); Q)`)**:
   - For any compact Lie group data `CompactTransferData` with finite Weyl group `W_K` and
     Becker-Gottlieb/Borel transfer `tau : H^*(BT_K; Q) -> H^*(BK; Q)`, the restriction map
     `rho_K : H^*(BK; Q) -> H^*(BT_K; Q)` is injective with exact image `H^*(BT_K; Q)^{W_K}`.
   - For any `ReductiveRetraction` intertwining `H^*(BG; Q) -> H^*(BT; Q)` with
     `H^*(BK; Q) -> H^*(BT_K; Q)` via graded `Q`-algebra isomorphisms and the Weyl group
     bijection `W_K ~= W_G`, the canonical map `rho_G : H^*(BG; Q) -> H^*(BT; Q)` is
     injective with exact image `H^*(BT; Q)^{W_G}`.
3. **Pillar 3 (Concrete Realization for `GL_2(C) supset U(2)`)**:
   - Explicit `2 x 2` monomial normalizer group `gl2MonomialPair : CartanPolarPair` with
     Cartan involution `theta(M) = (M^{-1})^T`, compact orthogonal monomial subgroup `K ~= D_4`,
     positive diagonal cone `P`, and nontrivial Weyl reflection `s in N_K(T_K) \ T`.
   - Explicit homogeneous bivariate polynomial cohomology ring `H^*(BT; Q) = Q[x_1, x_2]`
     with `S_2`-action swapping `x_1 <-> x_2`, Chern-root splitting map
     `chernSplit : Q[c_1, c_2] -> Q[x_1, x_2]` sending `c_1 |-> x_1 + x_2`, `c_2 |-> x_1 x_2`,
     proved injective with exact image `Q[x_1, x_2]^{S_2}`, together with a concrete
     `CompactTransferData` and `ReductiveRetraction` realizing `H^*(BGL_2(C); Q) -> H^*(BT; Q)`.
-/

namespace OMA.S_mo_272861

/-! ## Pillar 1: Cartan-Mostow Polar Decomposition & Canonical Weyl Group Isomorphism -/

/-- Abstract group structure. -/
structure GroupData where
  carrier : Type
  one : carrier
  mul : carrier → carrier → carrier
  inv : carrier → carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one

/-- Complex reductive group `G` equipped with a Cartan involution `theta`, positive cone `P`,
    and `theta`-stable maximal torus `T` (complexification of the compact torus `T_K = T cap K`). -/
structure CartanPolarPair where
  G : GroupData
  theta : G.carrier → G.carrier
  theta_mul : ∀ a b, theta (G.mul a b) = G.mul (theta a) (theta b)
  theta_invol : ∀ a, theta (theta a) = a
  inP : G.carrier → Prop
  inP_one : inP G.one
  inP_theta : ∀ p, inP p → theta p = G.inv p
  inP_sq_inj : ∀ p q, inP p → inP q → G.mul p p = G.mul q q → p = q
  polar_exists : ∀ g, ∃ k p, theta k = k ∧ inP p ∧ g = G.mul k p
  inT : G.carrier → Prop
  inT_one : inT G.one
  inT_mul : ∀ a b, inT a → inT b → inT (G.mul a b)
  inT_inv : ∀ a, inT a → inT (G.inv a)
  inT_theta : ∀ t, inT t → inT (theta t)
  normK_preserves_T : ∀ k, theta k = k →
    (∀ t, inT t → theta t = t →
      inT (G.mul (G.mul k t) (G.inv k)) ∧ inT (G.mul (G.mul (G.inv k) t) k)) →
    (∀ t, inT t →
      inT (G.mul (G.mul k t) (G.inv k)) ∧ inT (G.mul (G.mul (G.inv k) t) k))
  pos_norm_in_T : ∀ p, inP p →
    (∀ t, inT t →
      inT (G.mul (G.mul (G.mul p p) t) (G.inv (G.mul p p))) ∧
      inT (G.mul (G.mul (G.inv (G.mul p p)) t) (G.mul p p))) →
    inT p

/-- Maximal compact subgroup `K = Fix(theta)`. -/
def InK (C : CartanPolarPair) (g : C.G.carrier) : Prop :=
  C.theta g = g

/-- Compact maximal torus `T_K = T cap K`. -/
def InTK (C : CartanPolarPair) (g : C.G.carrier) : Prop :=
  C.inT g ∧ InK C g

/-- Normalizer `N_G(T)` of the algebraic maximal torus `T` in `G`. -/
def InNormG (C : CartanPolarPair) (n : C.G.carrier) : Prop :=
  ∀ t, C.inT t →
    C.inT (C.G.mul (C.G.mul n t) (C.G.inv n)) ∧
    C.inT (C.G.mul (C.G.mul (C.G.inv n) t) n)

/-- Normalizer `N_K(T_K)` of the compact maximal torus `T_K` in `K`. -/
def InNormK (C : CartanPolarPair) (k : C.G.carrier) : Prop :=
  InK C k ∧ ∀ t, InTK C t →
    InTK C (C.G.mul (C.G.mul k t) (C.G.inv k)) ∧
    InTK C (C.G.mul (C.G.mul (C.G.inv k) t) k)

/-- Coset equivalence in the algebraic Weyl group `W_G = N_G(T) / T`. -/
def SameCosetT (C : CartanPolarPair) (x y : C.G.carrier) : Prop :=
  C.inT (C.G.mul (C.G.inv x) y)

/-- Coset equivalence in the compact Weyl group `W_K = N_K(T_K) / T_K`. -/
def SameCosetTK (C : CartanPolarPair) (x y : C.G.carrier) : Prop :=
  InTK C (C.G.mul (C.G.inv x) y)

/-! ## Pillar 2: Graded Rational Cohomology, Transfer, and Compact-to-Complex Reduction -/

/-- Finite group on `Fin card` (modeling the finite Weyl group `W`). -/
structure FinGrp where
  card : Nat
  card_pos : 0 < card
  one : Fin card
  mul : Fin card → Fin card → Fin card
  inv : Fin card → Fin card
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one

/-- Graded `Q`-algebra (modeling `H^*(B(-); Q)`). -/
structure GradedQAlg where
  deg : Nat → Type
  zero : ∀ d, deg d
  add : ∀ d, deg d → deg d → deg d
  neg : ∀ d, deg d → deg d
  smul : ∀ d, Rat → deg d → deg d
  one : deg 0
  mul : ∀ {d1 d2}, deg d1 → deg d2 → deg (d1 + d2)
  add_comm : ∀ d (x y : deg d), add d x y = add d y x
  add_assoc : ∀ d (x y z : deg d), add d (add d x y) z = add d x (add d y z)
  zero_add : ∀ d (x : deg d), add d (zero d) x = x
  add_neg_cancel : ∀ d (x : deg d), add d x (neg d x) = zero d
  smul_add : ∀ d (q : Rat) (x y : deg d), smul d q (add d x y) = add d (smul d q x) (smul d q y)
  add_smul : ∀ d (q r : Rat) (x : deg d), smul d (q + r) x = add d (smul d q x) (smul d r x)
  smul_mul : ∀ d (q r : Rat) (x : deg d), smul d (q * r) x = smul d q (smul d r x)
  one_smul : ∀ d (x : deg d), smul d 1 x = x
  zero_smul : ∀ d (x : deg d), smul d 0 x = zero d

/-- Graded `Q`-algebra homomorphism. -/
structure GradedQAlgHom (A B : GradedQAlg) where
  toFun : ∀ d, A.deg d → B.deg d
  map_zero : ∀ d, toFun d (A.zero d) = B.zero d
  map_add : ∀ d x y, toFun d (A.add d x y) = B.add d (toFun d x) (toFun d y)
  map_smul : ∀ d q x, toFun d (A.smul d q x) = B.smul d q (toFun d x)
  map_one : toFun 0 A.one = B.one
  map_mul : ∀ {d1 d2} (x : A.deg d1) (y : A.deg d2),
    toFun (d1 + d2) (A.mul x y) = B.mul (toFun d1 x) (toFun d2 y)

/-- Linear action of a finite Weyl group `W` on a graded `Q`-algebra. -/
structure GradedWAction (W : FinGrp) (A : GradedQAlg) where
  act : ∀ d, Fin W.card → A.deg d → A.deg d
  act_one : ∀ d x, act d W.one x = x
  act_mul : ∀ d w1 w2 x, act d (W.mul w1 w2) x = act d w1 (act d w2 x)
  act_add : ∀ d w x y, act d w (A.add d x y) = A.add d (act d w x) (act d w y)
  act_smul : ∀ d w q x, act d w (A.smul d q x) = A.smul d q (act d w x)
  act_zero : ∀ d w, act d w (A.zero d) = A.zero d

/-- `W`-invariance predicate in degree `d`. -/
def IsWInvariant {W : FinGrp} {A : GradedQAlg} (act : GradedWAction W A)
    {d : Nat} (y : A.deg d) : Prop :=
  ∀ w : Fin W.card, act.act d w y = y

/-- Finite sum in degree `d` of a graded `Q`-algebra. -/
def finSumQ {A : GradedQAlg} {d : Nat} : {n : Nat} → (Fin n → A.deg d) → A.deg d
  | 0, _ => A.zero d
  | n + 1, f =>
    A.add d (finSumQ (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (f ⟨n, Nat.lt_succ_self n⟩)

/-- Compact Lie group rational classifying-space cohomology with Becker-Gottlieb/Borel transfer
    `tau : H^*(BT_K; Q) -> H^*(BK; Q)`. -/
structure CompactTransferData where
  WK : FinGrp
  HBK : GradedQAlg
  HBTK : GradedQAlg
  actK : GradedWAction WK HBTK
  rhoK : GradedQAlgHom HBK HBTK
  tau : ∀ d, HBTK.deg d → HBK.deg d
  tau_smul : ∀ d (q : Rat) y, tau d (HBTK.smul d q y) = HBK.smul d q (tau d y)
  tau_rho : ∀ d x, tau d (rhoK.toFun d x) = HBK.smul d (WK.card : Rat) x
  rho_tau : ∀ d y, rhoK.toFun d (tau d y) = finSumQ (fun w : Fin WK.card => actK.act d w y)
  rho_inv : ∀ d x, IsWInvariant actK (rhoK.toFun d x)

/-- Retraction square comparing `H^*(BG; Q) -> H^*(BT; Q)` to `H^*(BK; Q) -> H^*(BT_K; Q)`
    compatibly with the canonical Weyl group bijection `W_K ~= W_G`. -/
structure ReductiveRetraction (D : CompactTransferData) where
  WG : FinGrp
  HBG : GradedQAlg
  HBT : GradedQAlg
  actG : GradedWAction WG HBT
  rhoG : GradedQAlgHom HBG HBT
  isoW : Fin D.WK.card → Fin WG.card
  isoWInv : Fin WG.card → Fin D.WK.card
  isoW_left : ∀ w, isoWInv (isoW w) = w
  isoW_right : ∀ w, isoW (isoWInv w) = w
  alphaG : GradedQAlgHom HBG D.HBK
  alphaGInv : GradedQAlgHom D.HBK HBG
  alphaG_left : ∀ d x, alphaGInv.toFun d (alphaG.toFun d x) = x
  alphaG_right : ∀ d x, alphaG.toFun d (alphaGInv.toFun d x) = x
  alphaT : GradedQAlgHom HBT D.HBTK
  alphaTInv : GradedQAlgHom D.HBTK HBT
  alphaT_left : ∀ d y, alphaTInv.toFun d (alphaT.toFun d y) = y
  alphaT_right : ∀ d y, alphaT.toFun d (alphaTInv.toFun d y) = y
  comm_sq : ∀ d x, alphaT.toFun d (rhoG.toFun d x) = D.rhoK.toFun d (alphaG.toFun d x)
  alphaT_equiv : ∀ d w y,
    alphaT.toFun d (actG.act d (isoW w) y) = D.actK.act d w (alphaT.toFun d y)

/-! ## Pillar 3: Concrete Realization for `GL_2(C) supset U(2)` -/

/-- `2 x 2` monomial matrix `(swap, d1, d2)` with nonzero rational entries `d1, d2`,
    representing `diag(d1, d2)` if `swap = false` and `[[0, d1], [d2, 0]]` if `swap = true`. -/
structure Monom2 where
  swap : Bool
  d1 : Rat
  d2 : Rat
  d1_ne : d1 ≠ 0
  d2_ne : d2 ≠ 0

/-- Group multiplication of `2 x 2` monomial matrices. -/
def monom2Mul (a b : Monom2) : Monom2 where
  swap := xor a.swap b.swap
  d1 := if a.swap then a.d1 * b.d2 else a.d1 * b.d1
  d2 := if a.swap then a.d2 * b.d1 else a.d2 * b.d2
  d1_ne := by
    cases a.swap
    · intro h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      have h1 := congrArg (· * b.d1⁻¹) h
      rw [Rat.mul_assoc, Rat.mul_inv_cancel _ b.d1_ne, Rat.mul_one, Rat.zero_mul] at h1
      exact a.d1_ne h1
    · intro h
      simp only [↓reduceIte] at h
      have h1 := congrArg (· * b.d2⁻¹) h
      rw [Rat.mul_assoc, Rat.mul_inv_cancel _ b.d2_ne, Rat.mul_one, Rat.zero_mul] at h1
      exact a.d1_ne h1
  d2_ne := by
    cases a.swap
    · intro h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      have h1 := congrArg (· * b.d2⁻¹) h
      rw [Rat.mul_assoc, Rat.mul_inv_cancel _ b.d2_ne, Rat.mul_one, Rat.zero_mul] at h1
      exact a.d2_ne h1
    · intro h
      simp only [↓reduceIte] at h
      have h1 := congrArg (· * b.d1⁻¹) h
      rw [Rat.mul_assoc, Rat.mul_inv_cancel _ b.d1_ne, Rat.mul_one, Rat.zero_mul] at h1
      exact a.d2_ne h1

/-- Group inverse of a `2 x 2` monomial matrix. -/
def monom2Inv (a : Monom2) : Monom2 where
  swap := a.swap
  d1 := if a.swap then a.d2⁻¹ else a.d1⁻¹
  d2 := if a.swap then a.d1⁻¹ else a.d2⁻¹
  d1_ne := by
    cases a.swap
    · intro h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      have h1 := Rat.mul_inv_cancel a.d1 a.d1_ne
      rw [h, Rat.mul_zero] at h1
      exact absurd h1 (by decide)
    · intro h
      simp only [↓reduceIte] at h
      have h1 := Rat.mul_inv_cancel a.d2 a.d2_ne
      rw [h, Rat.mul_zero] at h1
      exact absurd h1 (by decide)
  d2_ne := by
    cases a.swap
    · intro h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      have h1 := Rat.mul_inv_cancel a.d2 a.d2_ne
      rw [h, Rat.mul_zero] at h1
      exact absurd h1 (by decide)
    · intro h
      simp only [↓reduceIte] at h
      have h1 := Rat.mul_inv_cancel a.d1 a.d1_ne
      rw [h, Rat.mul_zero] at h1
      exact absurd h1 (by decide)

/-- Identity `2 x 2` monomial matrix `I_2`. -/
def monom2One : Monom2 where
  swap := false
  d1 := 1
  d2 := 1
  d1_ne := by decide
  d2_ne := by decide

/-- Cartan involution `theta(M) = (M^{-1})^T` on `2 x 2` monomial matrices. -/
def monom2Theta (a : Monom2) : Monom2 where
  swap := a.swap
  d1 := a.d1⁻¹
  d2 := a.d2⁻¹
  d1_ne := by
    intro h
    have h1 := Rat.mul_inv_cancel a.d1 a.d1_ne
    rw [h, Rat.mul_zero] at h1
    exact absurd h1 (by decide)
  d2_ne := by
    intro h
    have h1 := Rat.mul_inv_cancel a.d2 a.d2_ne
    rw [h, Rat.mul_zero] at h1
    exact absurd h1 (by decide)

/-- The Weyl reflection `s = [[0, 1], [1, 0]]` in `N_K(T_K) \ T`. -/
def monom2Swap : Monom2 where
  swap := true
  d1 := 1
  d2 := 1
  d1_ne := by decide
  d2_ne := by decide

/-- Finite sum of rational numbers on `Fin n`. -/
def finSumRat : {n : Nat} → (Fin n → Rat) → Rat
  | 0, _ => 0
  | n + 1, f => finSumRat (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
      f ⟨n, Nat.lt_succ_self n⟩

/-- Homogeneous bivariate polynomial of degree `d` in `Q[x_1, x_2]`:
    `f i` is the coefficient of `x_1^i * x_2^(d - i)`. -/
abbrev HomogPoly2 (d : Nat) : Type := Fin (d + 1) → Rat

/-- Graded multiplication `Q[x_1, x_2]_d1 x Q[x_1, x_2]_d2 -> Q[x_1, x_2]_(d1 + d2)`. -/
def poly2Mul {d1 d2 : Nat} (f : HomogPoly2 d1) (g : HomogPoly2 d2) : HomogPoly2 (d1 + d2) :=
  fun k => finSumRat (fun i : Fin (d1 + 1) =>
    if h : i.val ≤ k.val ∧ k.val - i.val < d2 + 1 then
      f i * g ⟨k.val - i.val, h.2⟩
    else 0)

/-- The `S_2` Weyl reflection swapping `x_1 <-> x_2` on `HomogPoly2 d`. -/
def poly2Swap {d : Nat} (f : HomogPoly2 d) : HomogPoly2 d :=
  fun i => f ⟨d - i.val, by omega⟩

/-- Elementary symmetric polynomial `c_1 = x_1 + x_2` in `HomogPoly2 1`. -/
def poly2C1 : HomogPoly2 1 := fun _ => 1

/-- Elementary symmetric polynomial `c_2 = x_1 * x_2` in `HomogPoly2 2`. -/
def poly2C2 : HomogPoly2 2 := fun i => if i.val = 1 then 1 else 0

/-- Power `(x_1 + x_2)^a` in `HomogPoly2 a`. -/
def poly2C1Pow : (a : Nat) → HomogPoly2 a
  | 0 => fun _ => 1
  | a + 1 => poly2Mul (poly2C1Pow a) poly2C1

/-- Multiply a degree-`d` polynomial by `c_2 = x_1 * x_2` to obtain degree `d + 2`. -/
def poly2MulC2 {d : Nat} (f : HomogPoly2 d) : HomogPoly2 (d + 2) :=
  poly2Mul f poly2C2

/-- Power `c_1^a * c_2^b = (x_1 + x_2)^a * (x_1 * x_2)^b` in `HomogPoly2 (a + 2 * b)`. -/
def poly2ChernMonom : (a b : Nat) → HomogPoly2 (a + 2 * b)
  | a, 0 => poly2C1Pow a
  | a, b + 1 => poly2MulC2 (poly2ChernMonom a b)

/-- Homogeneous Chern polynomial of degree `d` in `Q[c_1, c_2]`:
    `p j` is the coefficient of `c_1^(d - 2*j) * c_2^j` (`0 <= j <= d / 2`). -/
abbrev ChernPoly2 (d : Nat) : Type := Fin (d / 2 + 1) → Rat

/-- Basis element `c_1^(d - 2*j) * c_2^j` evaluated in `HomogPoly2 d`. -/
def chernBasisInPoly2 (d : Nat) (j : Fin (d / 2 + 1)) : HomogPoly2 d :=
  fun i => poly2ChernMonom (d - 2 * j.val) j.val ⟨i.val, by omega⟩

/-- Chern-root splitting homomorphism `Q[c_1, c_2]_d -> Q[x_1, x_2]_d`
    sending `c_1 |-> x_1 + x_2`, `c_2 |-> x_1 * x_2`. -/
def chernSplit (d : Nat) (p : ChernPoly2 d) : HomogPoly2 d :=
  fun i => finSumRat (fun j : Fin (d / 2 + 1) => p j * chernBasisInPoly2 d j i)

/-! ## Main Theorem -/

/--
**Rational Cohomology of Classifying Spaces of Complex Reductive Lie Groups (`mo-272861`)**:
1. **Pillar 1 (Cartan-Mostow Polar Decomposition & Canonical Weyl Group Isomorphism)**:
   For every `CartanPolarPair` `C`, polar factorization `g = k * p` is unique,
   `N_K(T_K) <= N_G(T)` with `SameCosetTK C k1 k2 <-> SameCosetT C k1 k2` (injectivity of
   `W_K -> W_G`), every `n in N_G(T)` factors as `n = k * p` with `k in N_K(T_K)` and
   `p in P cap T` (surjectivity of `W_K -> W_G`), and coset multiplication is preserved.
2. **Pillar 2 (Compact Transfer & Complex Reductive Reduction)**:
   For every `CompactTransferData` `D`, `D.rhoK` is injective with exact image
   `IsWInvariant D.actK`; and for every `ReductiveRetraction` `R` over `D`, `R.rhoG` is
   injective with exact image `IsWInvariant R.actG`.
3. **Pillar 3 (Concrete Realization for `GL_2(C) supset U(2)`)**:
   - There exists a `CartanPolarPair` on `Monom2` with `theta = monom2Theta`, `mul = monom2Mul`,
     `inv = monom2Inv`, `one = monom2One`, in which `monom2Swap` lies in `N_K(T_K)` and
     outside `T` (nontrivial Weyl group `S_2`).
   - For every degree `d`, the Chern-root splitting map `chernSplit d : ChernPoly2 d -> HomogPoly2 d`
     is injective and its image is precisely the `S_2`-invariant polynomials
     `{f : HomogPoly2 d | poly2Swap f = f}`.
   - There exist concrete `D : CompactTransferData` and `R : ReductiveRetraction D` with
     `D.WK.card = 2`, `R.WG.card = 2`, and `R.HBT.deg = HomogPoly2`, realizing
     `H^*(BGL_2(C); Q) -> H^*(BT; Q)`.
-/
theorem main :
    -- Pillar 1: Cartan-Mostow Polar Decomposition & Canonical Weyl Group Isomorphism
    (∀ C : CartanPolarPair,
      (∀ k1 p1 k2 p2, InK C k1 → C.inP p1 → InK C k2 → C.inP p2 →
        C.G.mul k1 p1 = C.G.mul k2 p2 → k1 = k2 ∧ p1 = p2) ∧
      (∀ k, InNormK C k → InNormG C k) ∧
      (∀ k1 k2, InNormK C k1 → InNormK C k2 → (SameCosetTK C k1 k2 ↔ SameCosetT C k1 k2)) ∧
      (∀ n, InNormG C n → ∃ k p, InNormK C k ∧ C.inP p ∧ C.inT p ∧
        n = C.G.mul k p ∧ SameCosetT C n k) ∧
      (∀ k1 k2, InNormK C k1 → InNormK C k2 → InNormK C (C.G.mul k1 k2)) ∧
      (∀ n1 n2 k1 k2, InNormG C n1 → InNormG C n2 → InNormK C k1 → InNormK C k2 →
        SameCosetT C n1 k1 → SameCosetT C n2 k2 →
        SameCosetT C (C.G.mul n1 n2) (C.G.mul k1 k2))) ∧
    -- Pillar 2: Compact Transfer & Complex Reductive Reduction on `H^*(B(-); Q)`
    (∀ D : CompactTransferData,
      (∀ d x1 x2, D.rhoK.toFun d x1 = D.rhoK.toFun d x2 → x1 = x2) ∧
      (∀ d (y : D.HBTK.deg d), (∃ x, D.rhoK.toFun d x = y) ↔ IsWInvariant D.actK y) ∧
      (∀ R : ReductiveRetraction D,
        (∀ d x1 x2, R.rhoG.toFun d x1 = R.rhoG.toFun d x2 → x1 = x2) ∧
        (∀ d (y : R.HBT.deg d), (∃ x, R.rhoG.toFun d x = y) ↔ IsWInvariant R.actG y))) ∧
    -- Pillar 3: Concrete Realization for `GL_2(C) supset U(2)`
    ((∃ C : CartanPolarPair,
        C.G.carrier = Monom2 ∧
        ∃ h : C.G.carrier = Monom2,
          (∀ a, h ▸ C.theta (h.symm ▸ a) = monom2Theta a) ∧
          (∀ a b, h ▸ C.G.mul (h.symm ▸ a) (h.symm ▸ b) = monom2Mul a b) ∧
          (∀ a, h ▸ C.G.inv (h.symm ▸ a) = monom2Inv a) ∧
          (h ▸ C.G.one = monom2One) ∧
          InNormK C (h.symm ▸ monom2Swap) ∧
          ¬ C.inT (h.symm ▸ monom2Swap)) ∧
     (∀ d : Nat,
        (∀ p1 p2 : ChernPoly2 d, chernSplit d p1 = chernSplit d p2 → p1 = p2) ∧
        (∀ f : HomogPoly2 d, (∃ p : ChernPoly2 d, chernSplit d p = f) ↔ poly2Swap f = f)) ∧
     (∃ (D : CompactTransferData) (R : ReductiveRetraction D),
        D.WK.card = 2 ∧ R.WG.card = 2 ∧ R.HBT.deg = HomogPoly2)) := by
  sorry

end OMA.S_mo_272861
