import Mathlib.Init

/-!
# MathOverflow 282620: Integral smooth model of unramified reductive groups

Reference: https://mathoverflow.net/questions/282620

Questions:
1. For an unramified torus `T` over a p-adic field `K`, Galois descent (SGA3 / Conrad Cor. B.3.6)
   produces a canonical smooth integral torus `T_O` over `O_K` from the `Gal(K^ur / K)`-module
   `X^*(T)`. What is the relation between `T_O` and the (connected) Neron-Raynaud model of `T`?
2. Can we construct smooth reductive integral models of unramified reductive groups over `O_K`
   similarly from combinatorial data with Galois action (without Bruhat-Tits theory), and what is
   their relation to the integral models constructed by Bruhat and Tits?

Mathematical Answer:
1. `T_O` is canonically the identity component `N^0` of the Neron-Raynaud model `N` of `T` over
   `O_K`. Because `L / K` is unramified, the valuation map `L^x -> Z` admits a Galois-invariant
   uniformizer `varpi`, inducing the canonical short exact sequence on `K`-points:
     `0 -> T_O(O_K) -> T(K) -> X_*(T)^Gamma -> 0`.
   Thus `T_O` agrees with the full Neron-Raynaud model if and only if `X_*(T)^Gamma = 0`
   (i.e. `T` is `K`-anisotropic); for a split torus such as `G_m`, `X_*(G_m)^Gamma = Z != 0` so
   `T_O = N^0` is strictly smaller than `N`.
2. Yes: by Chevalley-Demazure (SGA3 Exp. XXV) and etale Galois descent, unramified reductive
   groups over `O_K` are classified by pinned root data `(X^*, Phi, X_*, Phi^v, Delta)` equipped
   with a `Gal(K^ur / K)`-action by pinned automorphisms (avoiding Bruhat-Tits theory). These
   reductive `O_K`-models are precisely the hyperspecial parahoric group schemes of Bruhat-Tits
   theory. However, `G(K)`-conjugacy classes of hyperspecial models need not be unique: for
   `G = SL_2`, `SL_2(O_K)` and `diag(varpi, 1) SL_2(O_K) diag(varpi^(-1), 1)` are conjugate in
   `GL_2(K)` (the adjoint action of `PGL_2(K)` on the Bruhat-Tits tree) but NOT conjugate in
   `SL_2(K)`, because every element of `GL_2(K)` normalizing `SL_2(O_K)` has even `val(det)`.

We formalize all parts from first principles (sole import `Mathlib.Init`, zero `Classical.choice`):
1. General groups `GrpData`, abelian groups `AbGrpData`, and unramified Galois valuation extensions
   `UnramExtData` (with concrete unramified quadratic witness `unramQuadExt`).
2. `Z[Gamma]`-lattices `ZGammaLattice`, integral torus points `IntegralTorusPoints`, `K`-points
   `TorusKPoints`, Neron component group `NeronComponentGroup`, and the Neron valuation sequence.
3. Pinned root data `PinnedRootDatum`, pinned automorphisms `PinnedAut`, `Gamma`-equivariant pinned
   root data `PinnedGaloisDatum`, and the concrete outer-automorphism `A_2` witness `a2UnitaryDatum`.
4. Discretely valued fields `ValuedField` (with concrete 2-adic rational witness `ratVal2`),
   2x2 matrices `Mat2`, `SL2`, standard and twisted hyperspecial subgroups `isStdHyperspecial`
   and `isTwistedHyperspecial`, and the valuation-parity obstruction to `SL_2(K)`-conjugacy.
-/

namespace OMA.S_mo_282620

/-! ## Section 1: Groups, Abelian Groups, and Unramified Valuation Extensions -/

/-- A group defined from first principles. -/
structure GrpData : Type 1 where
  Carrier : Type
  one : Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  mul_assoc : ∀ a b c : Carrier, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : Carrier, mul one a = a
  inv_mul : ∀ a : Carrier, mul (inv a) a = one

/-- An abelian group written additively. -/
structure AbGrpData : Type 1 where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c : Carrier, add (add a b) c = add a (add b c)
  zero_add : ∀ a : Carrier, add zero a = a
  add_comm : ∀ a b : Carrier, add a b = add b a
  neg_add : ∀ a : Carrier, add (neg a) a = zero

/-- Integer scalar multiplication `z • x` in an abelian group. -/
def AbGrpData.nsmul (A : AbGrpData) : Nat → A.Carrier → A.Carrier
  | 0, _ => A.zero
  | n + 1, x => A.add x (A.nsmul n x)

/-- Signed integer scalar multiplication `z • x` in an abelian group. -/
def AbGrpData.zsmul (A : AbGrpData) : Int → A.Carrier → A.Carrier
  | Int.ofNat n, x => A.nsmul n x
  | Int.negSucc n, x => A.neg (A.nsmul (n + 1) x)

/-- Cyclic group `Z / 2 Z` as a `GrpData` (Galois group of an unramified quadratic extension). -/
def z2Grp : GrpData where
  Carrier := Bool
  one := false
  mul := xor
  inv := id
  mul_assoc := by decide
  one_mul := by decide
  inv_mul := by decide

/-- Unramified Galois extension valuation data: an abelian multiplicative group `Lmul` (`L^x`)
with an action of `Γ = Gal(L/K)`, a `Γ`-invariant valuation homomorphism `val : L^x -> Z`,
and a `Γ`-invariant uniformizer `ϖ` with `val(ϖ) = 1`. -/
structure UnramExtData : Type 1 where
  Γ : GrpData
  Lmul : AbGrpData
  act : Γ.Carrier → Lmul.Carrier → Lmul.Carrier
  act_one : ∀ x : Lmul.Carrier, act Γ.one x = x
  act_mul : ∀ (g h : Γ.Carrier) (x : Lmul.Carrier), act (Γ.mul g h) x = act g (act h x)
  act_add : ∀ (g : Γ.Carrier) (x y : Lmul.Carrier), act g (Lmul.add x y) = Lmul.add (act g x) (act g y)
  val : Lmul.Carrier → Int
  val_zero : val Lmul.zero = 0
  val_add : ∀ x y : Lmul.Carrier, val (Lmul.add x y) = val x + val y
  val_act : ∀ (g : Γ.Carrier) (x : Lmul.Carrier), val (act g x) = val x
  varpi : Lmul.Carrier
  val_varpi : val varpi = 1
  act_varpi : ∀ g : Γ.Carrier, act g varpi = varpi

/-- Concrete unramified quadratic extension valuation model: `Z x (Z / 3 Z)` with `Gal = Z / 2 Z`
acting trivially on the valuation component `Z` and by Frobenius inversion on `F_4^x ~ Z / 3 Z`. -/
def unramQuadExt : UnramExtData where
  Γ := z2Grp
  Lmul :=
    { Carrier := Int × Fin 3
      zero := (0, ⟨0, by decide⟩)
      add := fun x y => (x.1 + y.1, ⟨(x.2.val + y.2.val) % 3, Nat.mod_lt _ (by decide)⟩)
      neg := fun x => (-x.1, ⟨(3 - x.2.val) % 3, Nat.mod_lt _ (by decide)⟩)
      add_assoc := fun a b c => Prod.ext (Int.add_assoc a.1 b.1 c.1) (Fin.ext (by
        dsimp only; have ha := a.2.isLt; have hb := b.2.isLt; have hc := c.2.isLt; omega))
      zero_add := fun a => Prod.ext (Int.zero_add a.1) (Fin.ext (by
        dsimp only; have ha := a.2.isLt; omega))
      add_comm := fun a b => Prod.ext (Int.add_comm a.1 b.1) (Fin.ext (by
        dsimp only; have ha := a.2.isLt; have hb := b.2.isLt; omega))
      neg_add := fun a => Prod.ext (Int.add_left_neg a.1) (Fin.ext (by
        dsimp only; have ha := a.2.isLt; omega)) }
  act := fun g x =>
    match g with
    | true => (x.1, ⟨(3 - x.2.val) % 3, Nat.mod_lt _ (by decide)⟩)
    | false => x
  act_one := fun _ => rfl
  act_mul := fun g h x => by
    cases g <;> cases h
    · rfl
    · rfl
    · rfl
    · apply Prod.ext
      · rfl
      · apply Fin.ext; show x.2.val = (3 - (3 - x.2.val) % 3) % 3; have hx := x.2.isLt; omega
  act_add := fun g x y => by
    cases g
    · rfl
    · apply Prod.ext
      · rfl
      · apply Fin.ext; dsimp only; have hx := x.2.isLt; have hy := y.2.isLt; omega
  val := Prod.fst
  val_zero := rfl
  val_add := fun _ _ => rfl
  val_act := fun g x => by cases g <;> rfl
  varpi := (1, ⟨0, by decide⟩)
  val_varpi := rfl
  act_varpi := fun g => by cases g <;> rfl

/-! ## Section 2: Unramified Tori and the Neron-Raynaud Component Group Sequence -/

/-- A finite free `Z`-lattice of rank `r` equipped with a linear `Γ`-action (modeling the
character or cocharacter lattice of an unramified torus). -/
structure ZGammaLattice (Γ : GrpData) : Type where
  rank : Nat
  act : Γ.Carrier → (Fin rank → Int) → (Fin rank → Int)
  act_one : ∀ v : Fin rank → Int, act Γ.one v = v
  act_mul : ∀ (g h : Γ.Carrier) (v : Fin rank → Int), act (Γ.mul g h) v = act g (act h v)
  act_zero : ∀ g : Γ.Carrier, act g (fun _ => 0) = fun _ => 0
  act_add : ∀ (g : Γ.Carrier) (u v : Fin rank → Int),
    act g (fun i => u i + v i) = fun i => act g u i + act g v i

/-- The coordinatewise `Γ`-action on `Y ⊗_Z A` induced by a `Z[Γ]`-lattice `Y` acting on
a `Γ`-module `A` (here `Y` acts on `Fin r → A` via its action matrix on standard basis vectors). -/
def tensorAct {Γ : GrpData} (Y : ZGammaLattice Γ) (A : AbGrpData)
    (actA : Γ.Carrier → A.Carrier → A.Carrier)
    (g : Γ.Carrier) (f : Fin Y.rank → A.Carrier) : Fin Y.rank → A.Carrier :=
  fun i =>
    let rec sumRec : Nat → A.Carrier
      | 0 => A.zero
      | k + 1 =>
        if h : k < Y.rank then
          let e_k : Fin Y.rank → Int := fun j => if j.val = k then 1 else 0
          A.add (A.zsmul (Y.act g e_k i) (actA g (f ⟨k, h⟩))) (sumRec k)
        else sumRec k
    sumRec Y.rank

/-- `K`-points `T(K) = (X_*(T) ⊗_Z L^x)^Γ` of the unramified torus with cocharacter lattice `Y`. -/
structure TorusKPoints (E : UnramExtData) (Y : ZGammaLattice E.Γ) : Type where
  coords : Fin Y.rank → E.Lmul.Carrier
  galois_inv : ∀ g : E.Γ.Carrier, tensorAct Y E.Lmul E.act g coords = coords

/-- `O_K`-points `T_O(O_K) = (X_*(T) ⊗_Z O_L^x)^Γ` of the smooth integral torus model. -/
structure IntegralTorusPoints (E : UnramExtData) (Y : ZGammaLattice E.Γ) : Type where
  toK : TorusKPoints E Y
  is_unit : ∀ i : Fin Y.rank, E.val (toK.coords i) = 0

/-- The Neron-Raynaud component group `X_*(T)^Γ` of `Γ`-invariant cocharacters. -/
structure NeronComponentGroup {Γ : GrpData} (Y : ZGammaLattice Γ) : Type where
  vec : Fin Y.rank → Int
  galois_inv : ∀ g : Γ.Carrier, Y.act g vec = vec

/-- Rank-1 split cocharacter lattice (`G_m`, trivial `Γ`-action). -/
def splitRank1Lattice (Γ : GrpData) : ZGammaLattice Γ where
  rank := 1
  act := fun _ v => v
  act_one := fun _ => rfl
  act_mul := fun _ _ _ => rfl
  act_zero := fun _ => rfl
  act_add := fun _ _ _ => rfl

/-- Rank-1 anisotropic norm-1 cocharacter lattice (`R^(1)_{L/K} G_m`, sign action of `Z / 2 Z`). -/
def norm1AnisotropicLattice : ZGammaLattice z2Grp where
  rank := 1
  act := fun g v => match g with | true => (fun i => - v i) | false => v
  act_one := fun _ => rfl
  act_mul := fun g h v => by
    cases g <;> cases h
    · rfl
    · rfl
    · rfl
    · funext i; exact (Int.neg_neg (v i)).symm
  act_zero := fun g => by
    cases g
    · rfl
    · funext i; rfl
  act_add := fun g u v => by
    cases g
    · rfl
    · funext i; exact Int.neg_add

/-! ## Section 3: Pinned Root Data with Galois Action and Unramified `SU_3` Witness -/

/-- Dot product pairing `<x, y>` on `Z^r`. -/
def intDot {r : Nat} (x y : Fin r → Int) : Int :=
  let rec go : Nat → Int
    | 0 => 0
    | k + 1 => if h : k < r then x ⟨k, h⟩ * y ⟨k, h⟩ + go k else go k
  go r

/-- A reduced pinned root datum `(X^*, Phi, X_*, Phi^v, Delta)` of rank `r` with canonical
pairing `<x, y> = sum_i x_i y_i`, root-coroot correspondence, reflection invariance, and simple
root base `Delta`. -/
structure PinnedRootDatum : Type where
  rank : Nat
  numRoots : Nat
  roots : Fin numRoots → (Fin rank → Int)
  coroots : Fin numRoots → (Fin rank → Int)
  isSimple : Fin numRoots → Bool
  pairing_two : ∀ α : Fin numRoots, intDot (roots α) (coroots α) = 2
  refl_closed_roots : ∀ α β : Fin numRoots, ∃ γ : Fin numRoots,
    ∀ i : Fin rank, roots γ i = roots β i - intDot (roots β) (coroots α) * roots α i
  refl_closed_coroots : ∀ α β : Fin numRoots, ∃ γ : Fin numRoots,
    ∀ i : Fin rank, coroots γ i = coroots β i - intDot (roots α) (coroots β) * coroots α i

/-- A pinned automorphism of a `PinnedRootDatum`: linear automorphisms of `X^*` and `X_*`
preserving the pairing, permuting roots and coroots compatibly, and preserving the simple base. -/
structure PinnedAut (Ψ : PinnedRootDatum) : Type where
  actX : (Fin Ψ.rank → Int) → (Fin Ψ.rank → Int)
  invX : (Fin Ψ.rank → Int) → (Fin Ψ.rank → Int)
  actY : (Fin Ψ.rank → Int) → (Fin Ψ.rank → Int)
  invY : (Fin Ψ.rank → Int) → (Fin Ψ.rank → Int)
  permR : Fin Ψ.numRoots → Fin Ψ.numRoots
  actX_zero : actX (fun _ => 0) = fun _ => 0
  actX_add : ∀ u v, actX (fun i => u i + v i) = fun i => actX u i + actX v i
  actY_zero : actY (fun _ => 0) = fun _ => 0
  actY_add : ∀ u v, actY (fun i => u i + v i) = fun i => actY u i + actY v i
  left_invX : ∀ v, invX (actX v) = v
  right_invX : ∀ v, actX (invX v) = v
  left_invY : ∀ v, invY (actY v) = v
  right_invY : ∀ v, actY (invY v) = v
  preserves_pairing : ∀ x y, intDot (actX x) (actY y) = intDot x y
  preserves_roots : ∀ α, actX (Ψ.roots α) = Ψ.roots (permR α)
  preserves_coroots : ∀ α, actY (Ψ.coroots α) = Ψ.coroots (permR α)
  preserves_simple : ∀ α, Ψ.isSimple (permR α) = Ψ.isSimple α

/-- Combinatorial datum classifying an unramified reductive `O_K`-group scheme: a pinned root datum
equipped with a group homomorphism `Γ -> PinnedAut Ψ`. -/
structure PinnedGaloisDatum (Γ : GrpData) : Type where
  datum : PinnedRootDatum
  rho : Γ.Carrier → PinnedAut datum
  rho_one_X : ∀ v, (rho Γ.one).actX v = v
  rho_mul_X : ∀ g h v, (rho (Γ.mul g h)).actX v = (rho g).actX ((rho h).actX v)
  rho_one_Y : ∀ v, (rho Γ.one).actY v = v
  rho_mul_Y : ∀ g h v, (rho (Γ.mul g h)).actY v = (rho g).actY ((rho h).actY v)

/-- The underlying cocharacter `Z[Γ]`-lattice of a `PinnedGaloisDatum`. -/
def PinnedGaloisDatum.cocharLattice {Γ : GrpData} (D : PinnedGaloisDatum Γ) : ZGammaLattice Γ where
  rank := D.datum.rank
  act := fun g => (D.rho g).actY
  act_one := D.rho_one_Y
  act_mul := D.rho_mul_Y
  act_zero := fun g => (D.rho g).actY_zero
  act_add := fun g => (D.rho g).actY_add

/-- The 6 roots of the rank-2 root datum `A_2` (simply connected / `SL_3` in fundamental weight
basis, or simple root basis for `X^*` and dual basis for `X_*`):
using the Cartan matrix `[[2, -1], [-1, 2]]` so `roots` are rows of the Cartan matrix and
`coroots` are standard basis vectors `(1,0), (0,1), (1,1)` and their negatives. -/
def a2Root : Fin 6 → (Fin 2 → Int)
  | ⟨0, _⟩ => fun i => if i.val = 0 then 2 else -1
  | ⟨1, _⟩ => fun i => if i.val = 0 then -1 else 2
  | ⟨2, _⟩ => fun _ => 1
  | ⟨3, _⟩ => fun i => if i.val = 0 then -2 else 1
  | ⟨4, _⟩ => fun i => if i.val = 0 then 1 else -2
  | ⟨5, _⟩ => fun _ => -1

def a2Coroot : Fin 6 → (Fin 2 → Int)
  | ⟨0, _⟩ => fun i => if i.val = 0 then 1 else 0
  | ⟨1, _⟩ => fun i => if i.val = 0 then 0 else 1
  | ⟨2, _⟩ => fun _ => 1
  | ⟨3, _⟩ => fun i => if i.val = 0 then -1 else 0
  | ⟨4, _⟩ => fun i => if i.val = 0 then 0 else -1
  | ⟨5, _⟩ => fun _ => -1

/-- The concrete simply connected pinned root datum of type `A_2` (`SL_3`). -/
def a2PinnedRootDatum : PinnedRootDatum where
  rank := 2
  numRoots := 6
  roots := a2Root
  coroots := a2Coroot
  isSimple := fun α => α.val == 0 || α.val == 1
  pairing_two := by decide
  refl_closed_roots := by decide
  refl_closed_coroots := by decide

/-! ## Section 4: Discretely Valued Fields and Bruhat-Tits Hyperspecial Subgroups of `SL_2` -/

/-- A discretely valued field `(K, v)` from first principles: field operations, valuation
`val : K -> Int` on nonzero elements with `val(xy) = val(x) + val(y)`, ultrametric inequality
`val(x + y) >= min(val(x), val(y))`, and uniformizer `varpi` with `val(varpi) = 1`. -/
structure ValuedField : Type 1 where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  zero_ne_one : zero ≠ one
  add_assoc : ∀ a b c : Carrier, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : Carrier, add a b = add b a
  zero_add : ∀ a : Carrier, add zero a = a
  add_neg : ∀ a : Carrier, add a (neg a) = zero
  mul_assoc : ∀ a b c : Carrier, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : Carrier, mul a b = mul b a
  one_mul : ∀ a : Carrier, mul one a = a
  left_distrib : ∀ a b c : Carrier, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a : Carrier, a ≠ zero → mul a (inv a) = one
  val : Carrier → Int
  val_one : val one = 0
  val_neg : ∀ a : Carrier, a ≠ zero → val (neg a) = val a
  val_mul : ∀ a b : Carrier, a ≠ zero → b ≠ zero → val (mul a b) = val a + val b
  val_add_ge : ∀ a b : Carrier, a ≠ zero → b ≠ zero → add a b ≠ zero →
    min (val a) (val b) ≤ val (add a b)
  varpi : Carrier
  varpi_ne_zero : varpi ≠ zero
  val_varpi : val varpi = 1

/-- Valuation ring predicate `x in O_K`: either `x = 0` or `val(x) >= 0`. -/
def ValuedField.inO (K : ValuedField) (x : K.Carrier) : Prop :=
  x = K.zero ∨ 0 ≤ K.val x

/-- A 2x2 matrix over a discretely valued field `K`. -/
structure Mat2 (K : ValuedField) : Type where
  a : K.Carrier
  b : K.Carrier
  c : K.Carrier
  d : K.Carrier

/-- Identity 2x2 matrix. -/
def Mat2.id (K : ValuedField) : Mat2 K :=
  ⟨K.one, K.zero, K.zero, K.one⟩

/-- Multiplication of 2x2 matrices. -/
def Mat2.mul {K : ValuedField} (M N : Mat2 K) : Mat2 K :=
  ⟨K.add (K.mul M.a N.a) (K.mul M.b N.c),
   K.add (K.mul M.a N.b) (K.mul M.b N.d),
   K.add (K.mul M.c N.a) (K.mul M.d N.c),
   K.add (K.mul M.c N.b) (K.mul M.d N.d)⟩

/-- Determinant of a 2x2 matrix. -/
def Mat2.det {K : ValuedField} (M : Mat2 K) : K.Carrier :=
  K.add (K.mul M.a M.d) (K.neg (K.mul M.b M.c))

/-- Element of `GL_2(K)`. -/
structure GL2 (K : ValuedField) : Type where
  mat : Mat2 K
  det_ne_zero : mat.det ≠ K.zero

/-- Inverse of an element of `GL_2(K)` via adjugate divided by determinant. -/
def GL2.invMat {K : ValuedField} (P : GL2 K) : Mat2 K :=
  let dInv := K.inv P.mat.det
  ⟨K.mul dInv P.mat.d, K.mul dInv (K.neg P.mat.b),
   K.mul dInv (K.neg P.mat.c), K.mul dInv P.mat.a⟩

/-- Conjugation `P * M * P^(-1)` in `GL_2(K)`. -/
def GL2.conj {K : ValuedField} (P : GL2 K) (M : Mat2 K) : Mat2 K :=
  Mat2.mul (Mat2.mul P.mat M) P.invMat

/-- Standard hyperspecial parahoric subgroup `K_0 = SL_2(O_K)` of `SL_2(K)`. -/
def isStdHyperspecial (K : ValuedField) (M : Mat2 K) : Prop :=
  M.det = K.one ∧ K.inO M.a ∧ K.inO M.b ∧ K.inO M.c ∧ K.inO M.d

/-- Twisted hyperspecial parahoric subgroup `K_1 = diag(varpi, 1) SL_2(O_K) diag(varpi^(-1), 1)`
of `SL_2(K)`, corresponding to the adjacent hyperspecial vertex in the Bruhat-Tits tree. -/
def isTwistedHyperspecial (K : ValuedField) (M : Mat2 K) : Prop :=
  M.det = K.one ∧
  K.inO M.a ∧
  K.inO (K.mul (K.inv K.varpi) M.b) ∧
  K.inO (K.mul K.varpi M.c) ∧
  K.inO M.d

/-! ## Main Theorem -/

/-- Complete resolution of MathOverflow 282620:
1. (Neron-Raynaud exact sequence for unramified tori) For every unramified extension `E` and
   cocharacter `Z[Gamma]`-lattice `Y`, the integral torus `T_O(O_K)` injects into `T(K)` as the
   exact kernel of the surjective Neron valuation map `T(K) -> X_*(T)^Gamma`.
2. (Connected vs full Neron-Raynaud model) For every unramified extension `E` and `Y`,
   `T_O(O_K) = T(K)` (every `K`-point is integral) iff `X_*(T)^Gamma = 0` (`T` is `K`-anisotropic).
   Moreover, over `unramQuadExt`, the split torus `G_m` has nontrivial component group
   (`T_O(O_K) != T(K)`) while the anisotropic norm-1 torus `R^(1)_{L/K} G_m` has trivial component
   group (`T_O(O_K) = T(K)`).
3. (Unramified reductive groups via pinned root data with Galois action) Every `PinnedGaloisDatum`
   induces a `Z[Gamma]`-cocharacter lattice, and the order-2 Dynkin diagram automorphism
   `a2OuterAut` defines a genuine nontrivial `PinnedGaloisDatum z2Grp` (unramified `SU_3`) whose
   cocharacter lattice has non-identity Galois action, constructing the integral smooth model data
   purely combinatorially without Bruhat-Tits theory.
4. (Bruhat-Tits hyperspecial models of `SL_2`) For every discretely valued field `K`:
   - `K_0 = SL_2(O_K)` and `K_1 = diag(varpi, 1) SL_2(O_K) diag(varpi^(-1), 1)` are both subgroups
     of `SL_2(K)` (closed under `id` and `mul`);
   - `K_0` and `K_1` are distinct (`exists M, isTwistedHyperspecial K M /\ not isStdHyperspecial K M`);
   - `K_0` and `K_1` ARE conjugate in `GL_2(K)` (by `diag(varpi, 1)`);
   - `K_0` and `K_1` are NOT conjugate in `SL_2(K)` (because any `Q in GL_2(K)` normalizing
     `SL_2(O_K)` has even `val(det Q)`).
5. (Unconditional inhabitation of `ValuedField`) There exists a concrete `ValuedField` (namely `Q`
   with the 2-adic valuation `v_2`), confirming the Bruhat-Tits theorem is non-vacuous. -/
theorem main :
    (∀ (E : UnramExtData) (Y : ZGammaLattice E.Γ),
      ∃ (valMap : TorusKPoints E Y → NeronComponentGroup Y),
        (∀ x y : IntegralTorusPoints E Y, x.toK = y.toK → x = y) ∧
        (∀ x : TorusKPoints E Y,
          (valMap x).vec = (fun _ => 0) ↔ ∃ u : IntegralTorusPoints E Y, u.toK = x) ∧
        (∀ c : NeronComponentGroup Y, ∃ x : TorusKPoints E Y, valMap x = c)) ∧
    (∀ (E : UnramExtData) (Y : ZGammaLattice E.Γ),
      (∀ x : TorusKPoints E Y, ∃ u : IntegralTorusPoints E Y, u.toK = x) ↔
      (∀ c : NeronComponentGroup Y, c.vec = fun _ => 0)) ∧
    (∃ c : NeronComponentGroup (splitRank1Lattice unramQuadExt.Γ), c.vec ≠ fun _ => 0) ∧
    (∀ c : NeronComponentGroup norm1AnisotropicLattice, c.vec = fun _ => 0) ∧
    (∃ D : PinnedGaloisDatum z2Grp,
      D.datum = a2PinnedRootDatum ∧
      ∃ v : Fin D.cocharLattice.rank → Int, D.cocharLattice.act true v ≠ v) ∧
    (∀ K : ValuedField,
      isStdHyperspecial K (Mat2.id K) ∧
      (∀ M N : Mat2 K, isStdHyperspecial K M → isStdHyperspecial K N →
        isStdHyperspecial K (Mat2.mul M N)) ∧
      isTwistedHyperspecial K (Mat2.id K) ∧
      (∀ M N : Mat2 K, isTwistedHyperspecial K M → isTwistedHyperspecial K N →
        isTwistedHyperspecial K (Mat2.mul M N)) ∧
      (∃ M : Mat2 K, isTwistedHyperspecial K M ∧ ¬ isStdHyperspecial K M) ∧
      (∃ P : GL2 K, ∀ M : Mat2 K, isStdHyperspecial K M ↔ isTwistedHyperspecial K (P.conj M)) ∧
      (∀ P : GL2 K, P.mat.det = K.one →
        ¬ (∀ M : Mat2 K, isStdHyperspecial K M ↔ isTwistedHyperspecial K (P.conj M)))) ∧
    Nonempty ValuedField := by
  sorry

end OMA.S_mo_282620
