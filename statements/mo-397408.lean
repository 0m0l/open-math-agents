import Mathlib.Algebra.Group.Defs

/-!
# Special Parahoric Subgroups of Unramified Odd Unitary Groups (mo-397408)

Let `E / F` be an unramified quadratic extension of `p`-adic fields (`p ≥ 3`) and
`n = 2m + 1`. The quasi-split unitary group `G = U_{2m+1}(F)`, its derived group
`SU_{2m+1}(F)`, and its similitude group `J = GU_{2m+1}(F)` share the same reduced
Bruhat–Tits building, whose affine root system is of non-reduced type `C-BC_m`.

In the 2-scaled standard apartment `A = ℤ^m` (where `y ∈ ℤ^m` represents the point
`x = y / 2` in the standard apartment `ℝ^m`), the affine root hyperplanes are:
* short roots `±e_i`: `y_i ∈ 2ℤ` (corresponding to `x_i ∈ ℤ`),
* long roots `±2e_i`: `y_i ∈ ℤ` (corresponding to `x_i ∈ (1/2)ℤ`),
* medium roots `±e_i ± e_j` (`i < j`): `y_i - y_j ∈ 2ℤ` and `y_i + y_j ∈ 2ℤ`.

The fundamental alcove `1/2 ≥ x_1 ≥ ⋯ ≥ x_m ≥ 0` has `m + 1` vertices
`v_t = (1/2, …, 1/2, 0, …, 0)` (`t = 0, …, m`), indexing the `m + 1` conjugacy classes
of maximal parahoric subgroups.

We formalize from first principles:
1. The exact Bruhat–Tits classification of special vertices (both via affine root
   hyperplane directions and via surjectivity of the affine Weyl stabilizer onto
   the finite hyperoctahedral Weyl group `W_0 = W(B_m)`): a vertex `v_t` is special
   if and only if `t = 0` or `t = m` (exactly 2 conjugacy classes for `m ≥ 1`),
   and hyperspecial if and only if `t = 0` (uniquely 1 conjugacy class).
2. The exact parabolic stabilizer characterization: a signed permutation `w ∈ W_0`
   lifts to `Stab_{W_aff}(v_t)` if and only if `w` preserves the prefix `{i < t}`,
   yielding the subgroup `W(B_t) × W(B_{m-t})`.
3. For every `m ≥ 2` and interior vertex `0 < t < m`, `v_t` is not special.
4. The Hermitian lattice-chain model `stdLattice m t` (`ϖ L^∨ ⊆ L ⊆ L^∨`) with
   exact quotient dimension `dim(L^∨ / L) = 2t` (so `dim(L / ϖ L^∨) = 2(m - t) + 1`),
   self-dual if and only if `t = 0`.
5. Invariance under passing from `U_{2m+1}(F)` to `GU_{2m+1}(F)`: the extended
   apartment stabilizer gives the exact same special vertices `t = 0, m`, and for
   odd `n = 2m + 1` over unramified `E / F`, the determinant-similitude valuation
   equation `(2m + 1) v_c = 2 v_det` forces every similitude factor to have even
   valuation.
-/

namespace OMA.S_mo_397408

/-- The 2-scaled Bruhat–Tits apartment `ℤ^m` of `SU_{2m+1}(F)` / `U_{2m+1}(F)`,
where `y : Fin m → Int` represents the half-integral point `x = y / 2`. -/
abbrev Apartment (m : Nat) := Fin m → Int

/-- The `t`-th vertex `v_t = (1/2, …, 1/2, 0, …, 0)` (`t` copies of `1/2`,
`m - t` copies of `0`) of the fundamental alcove, in 2-scaled coordinates. -/
def alcoveVertex (m : Nat) (t : Fin (m + 1)) : Apartment m :=
  fun i => if i.val < t.val then 1 else 0

/-- A vertex `y` in the 2-scaled apartment of type `C-BC_m` is special in the sense
of Bruhat–Tits theory iff every finite root hyperplane direction has a parallel
affine root hyperplane passing through `y`. Since coordinate hyperplanes
`2e_i(y/2) = y_i ∈ ℤ` pass through every point of `ℤ^m`, this reduces to
`2 ∣ (y_i - y_j)` and `2 ∣ (y_i + y_j)` for all `i < j`. -/
def IsSpecialVertex (m : Nat) (y : Apartment m) : Prop :=
  ∀ i j : Fin m, i.val < j.val → 2 ∣ (y i - y j) ∧ 2 ∣ (y i + y j)

/-- A vertex `y` is hyperspecial iff it is special and every short root `e_i` also
takes an integer value at `y / 2`, i.e., `2 ∣ y_i` for all `i`. -/
def IsHyperspecialVertex (m : Nat) (y : Apartment m) : Prop :=
  IsSpecialVertex m y ∧ ∀ i : Fin m, 2 ∣ y i

/-- An element of the finite hyperoctahedral Weyl group `W_0 = W(B_m) = (±1)^m ⋊ S_m`,
given by a permutation `(toFun, invFun)` of `Fin m` together with coordinate signs. -/
structure SignedPerm (m : Nat) where
  toFun : Fin m → Fin m
  invFun : Fin m → Fin m
  left_inv : ∀ i, invFun (toFun i) = i
  right_inv : ∀ i, toFun (invFun i) = i
  sign : Fin m → Bool

/-- The linear action of `w ∈ W(B_m)` on the 2-scaled apartment `ℤ^m`. -/
def SignedPerm.act {m : Nat} (w : SignedPerm m) (y : Apartment m) : Apartment m :=
  fun i => if w.sign i then -(y (w.invFun i)) else y (w.invFun i)

/-- An element of the affine Weyl group `W_aff = (2ℤ)^m ⋊ W(B_m)` of type `C-BC_m`,
where `shift : Fin m → Int` represents the translation `2 * shift ∈ (2ℤ)^m`. -/
structure AffineWeylElem (m : Nat) where
  shift : Fin m → Int
  linear : SignedPerm m

/-- The affine action of `g = (2 * shift, w) ∈ W_aff` on the 2-scaled apartment `ℤ^m`. -/
def AffineWeylElem.act {m : Nat} (g : AffineWeylElem m) (y : Apartment m) : Apartment m :=
  fun i => g.linear.act y i + 2 * g.shift i

/-- Group-theoretic Bruhat–Tits characterization of a special vertex: the linear-part
map `Stab_{W_aff}(y) → W_0` is surjective. -/
def HasFullWeylStabilizer (m : Nat) (y : Apartment m) : Prop :=
  ∀ w : SignedPerm m, ∃ g : AffineWeylElem m, g.linear = w ∧ g.act y = y

/-- A signed permutation `w ∈ W(B_m)` lies in the parabolic subgroup `W(B_t) × W(B_{m-t})`
iff its underlying permutation preserves the prefix `{i : Fin m | i.val < t.val}`. -/
def PreservesPrefix {m : Nat} (t : Fin (m + 1)) (w : SignedPerm m) : Prop :=
  ∀ i : Fin m, (w.toFun i).val < t.val ↔ i.val < t.val

/-- Recursive sum of an integer-valued function on `Fin m`. -/
def sumFin : (m : Nat) → (Fin m → Int) → Int
  | 0, _ => 0
  | k + 1, f => sumFin k (fun i => f i.castSucc) + f ⟨k, Nat.lt_succ_self k⟩

/-- Valuation profile of a diagonal `O_E`-lattice in the standard Hermitian space
`E^{2m+1}` with hyperbolic pairs `(e_i, e_{-i})` (`1 ≤ i ≤ m`) and anisotropic
unit vector `e_0`. -/
structure LatticeProfile (m : Nat) where
  posVal : Fin m → Int
  midVal : Int
  negVal : Fin m → Int

/-- The Hermitian dual lattice `L^∨` reverses and negates the hyperbolic valuations. -/
def LatticeProfile.dual {m : Nat} (L : LatticeProfile m) : LatticeProfile m where
  posVal := fun i => -L.negVal i
  midVal := -L.midVal
  negVal := fun i => -L.posVal i

/-- The parahoric inclusion condition `ϖ L^∨ ⊆ L ⊆ L^∨` in coordinate valuations. -/
def LatticeProfile.IsParahoricChain {m : Nat} (L : LatticeProfile m) : Prop :=
  (∀ i, L.dual.posVal i ≤ L.posVal i ∧ L.posVal i ≤ L.dual.posVal i + 1) ∧
  (L.dual.midVal ≤ L.midVal ∧ L.midVal ≤ L.dual.midVal + 1) ∧
  (∀ i, L.dual.negVal i ≤ L.negVal i ∧ L.negVal i ≤ L.dual.negVal i + 1)

/-- Self-duality of a Hermitian lattice (`L = L^∨`). -/
def LatticeProfile.IsSelfDual {m : Nat} (L : LatticeProfile m) : Prop :=
  L = L.dual

/-- The standard maximal parahoric lattice `L_t` corresponding to alcove vertex `v_t`:
`ϖ O_E` on `e_1, …, e_t` and `O_E` on all remaining basis vectors. -/
def stdLattice (m : Nat) (t : Fin (m + 1)) : LatticeProfile m where
  posVal := fun i => if i.val < t.val then 1 else 0
  midVal := 0
  negVal := fun _ => 0

/-- Dimension of the finite-field quotient `L^∨ / L` over `𝔽_{q^2}` for a lattice
satisfying `L ⊆ L^∨`. -/
def quotientDualDim (m : Nat) (L : LatticeProfile m) : Int :=
  (L.midVal - L.dual.midVal) +
    sumFin m (fun i => (L.posVal i - L.dual.posVal i) + (L.negVal i - L.dual.negVal i))

/-- The extended Bruhat–Tits apartment `A_GU = A_U × ℤ` of `GU_{2m+1}(F)`, where
the second coordinate records the central similitude cocharacter. -/
abbrev ExtendedApartment (m : Nat) := Apartment m × Int

/-- The affine Weyl group `W_aff` acts on the extended apartment `A_GU` trivially
on the central coordinate. -/
def AffineWeylElem.actGU {m : Nat} (g : AffineWeylElem m)
    (p : ExtendedApartment m) : ExtendedApartment m :=
  (g.act p.1, p.2)

/-- Specialness of a point in the extended apartment of `GU_{2m+1}(F)` via
surjectivity of its affine Weyl stabilizer onto `W_0`. -/
def HasFullWeylStabilizerGU (m : Nat) (p : ExtendedApartment m) : Prop :=
  ∀ w : SignedPerm m, ∃ g : AffineWeylElem m, g.linear = w ∧ g.actGU p = p

/-- Complete classification of special and hyperspecial maximal parahoric vertices
for unramified odd unitary groups `U_{2m+1}(F)` and similitude groups `GU_{2m+1}(F)`. -/
theorem main :
    (∀ (m : Nat) (t : Fin (m + 1)),
      (IsSpecialVertex m (alcoveVertex m t) ↔ t.val = 0 ∨ t.val = m) ∧
      (HasFullWeylStabilizer m (alcoveVertex m t) ↔ t.val = 0 ∨ t.val = m)) ∧
    (∀ (m : Nat) (t : Fin (m + 1)),
      IsHyperspecialVertex m (alcoveVertex m t) ↔ t.val = 0) ∧
    (∀ (m : Nat) (t : Fin (m + 1)) (w : SignedPerm m),
      (∃ g : AffineWeylElem m, g.linear = w ∧ g.act (alcoveVertex m t) = alcoveVertex m t) ↔
      PreservesPrefix t w) ∧
    (∀ (m : Nat) (t : Fin (m + 1)), 0 < t.val → t.val < m →
      ¬ IsSpecialVertex m (alcoveVertex m t) ∧ ¬ HasFullWeylStabilizer m (alcoveVertex m t)) ∧
    (∀ (m : Nat) (t : Fin (m + 1)),
      (stdLattice m t).IsParahoricChain ∧
      quotientDualDim m (stdLattice m t) = 2 * (t.val : Int) ∧
      ((stdLattice m t).IsSelfDual ↔ t.val = 0)) ∧
    (∀ (m : Nat) (t : Fin (m + 1)) (z : Int),
      HasFullWeylStabilizerGU m (alcoveVertex m t, z) ↔ t.val = 0 ∨ t.val = m) ∧
    (∀ (m : Nat) (vc vdet : Int),
      ((2 * m + 1 : Nat) : Int) * vc = 2 * vdet → 2 ∣ vc) := by
  sorry

end OMA.S_mo_397408
