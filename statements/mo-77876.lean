import Mathlib.Init

/-!
# Relationship Between Pairings on Principally Polarized Abelian Varieties (mo-77876)

We formalize from first principles the exact relationship between the three alternating
pairings on a `g`-dimensional principally polarized complex abelian variety `X = C^g / Lambda`:

1. **Riemann Form & Intersection Pairing (`riemannForm`, `polMap`)**:
   On the rank-`2g` symplectic lattice `Lambda_g = (Fin g -> Int) x (Fin g -> Int)`, the
   symplectic Riemann / intersection form `E_g((u, v), (u', v')) = sum_i (u_i v'_i - v_i u'_i)`
   is alternating, skew-symmetric, `Z`-bilinear, satisfies the canonical symplectic basis
   identities, and induces a unimodular isomorphism `polMap g : Lambda_g -> Lambda_g^vee`
   representing the principal polarization `lambda : X -> X^vee`.

2. **Canonical & `lambda`-Twisted Weil Pairing = Exponential of Riemann Form (`twistedWeil`)**:
   Under `mu_n ~= Z / nZ` (via `k mod n <-> exp(2*pi*i*k/n)`) and `X[n] ~= Lambda_g / n*Lambda_g`,
   the canonical Weil pairing `e_n(x/n, l/n) = l(x) mod n` composed with the principal
   polarization `polMap g` agrees identically with the exponential of the Riemann form on
   `(1/n)Lambda_g`: `twistedWeil g n x y = (riemannForm g x y) % n`. It vanishes identically
   on `Lambda_g` (`n = 1` or multiples of `n`), descends cleanly to `X[n] x X[n]`, is
   alternating and bilinear modulo `n`, and is strictly non-degenerate on `X[n]` for every `n >= 1`.

3. **Tate-Module Level Compatibility**:
   For all `m, n >= 1`, `m * twistedWeil g (m * n) x y === m * twistedWeil g n x y (mod m*n)`,
   expressing `e_{mn}^lambda(P, Q)^m = e_n^lambda(mP, mQ)`.

4. **Simultaneous `Sp(2g, Z)` Invariance**:
   Every symplectic lattice automorphism simultaneously preserves the Riemann form, the
   intersection pairing, and the `lambda`-twisted Weil pairing at every level `n`, witnessed
   explicitly by the non-trivial shear in `Sp(2, Z)`.

5. **Sharpness Contrast (Non-Principal Polarization)**:
   For a non-principal polarization of type `d = (2)` on `g = 1`, the induced Weil pairing at
   level `n = 2` has a non-trivial radical (a non-zero 2-torsion element orthogonal to all of `X[2]`),
   demonstrating that all-level non-degeneracy requires principality.
-/

namespace OMA.S_mo_77876

/-- Finite sum of `g` integers indexed by `Fin g`. -/
def finSum : (g : Nat) → (Fin g → Int) → Int
  | 0, _ => 0
  | g + 1, u => finSum g (fun i => u ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + u ⟨g, Nat.lt_succ_self g⟩

/-- Elements `(u, v)` of the rank-`2g` period lattice `Lambda_g ~= Z^g x Z^g`
in a symplectic basis `(e_1, ..., e_g, f_1, ..., f_g)`. -/
structure LatticeVec (g : Nat) where
  u : Fin g → Int
  v : Fin g → Int

/-- Dual lattice `Lambda_g^vee = Hom_Z(Lambda_g, Z)` represented by coordinate pairs `(a, b)`
acting by `dualEval g (a, b) (u, v) = sum_i (a_i * u_i + b_i * v_i)`. -/
structure DualVec (g : Nat) where
  a : Fin g → Int
  b : Fin g → Int

/-- Zero vector in `Lambda_g`. -/
def lZero (g : Nat) : LatticeVec g :=
  ⟨fun _ => 0, fun _ => 0⟩

/-- Addition in `Lambda_g`. -/
def lAdd {g : Nat} (x y : LatticeVec g) : LatticeVec g :=
  ⟨fun i => x.u i + y.u i, fun i => x.v i + y.v i⟩

/-- Integer scalar multiplication in `Lambda_g`. -/
def lSmul {g : Nat} (c : Int) (x : LatticeVec g) : LatticeVec g :=
  ⟨fun i => c * x.u i, fun i => c * x.v i⟩

/-- Canonical symplectic basis vector `e_k` (`u_k = 1`, all other entries `0`). -/
def basisE (g : Nat) (k : Fin g) : LatticeVec g :=
  ⟨fun i => if i = k then 1 else 0, fun _ => 0⟩

/-- Canonical symplectic basis vector `f_k` (`v_k = 1`, all other entries `0`). -/
def basisF (g : Nat) (k : Fin g) : LatticeVec g :=
  ⟨fun _ => 0, fun i => if i = k then 1 else 0⟩

/-- Canonical evaluation pairing `Lambda_g^vee x Lambda_g -> Z`. -/
def dualEval (g : Nat) (ℓ : DualVec g) (x : LatticeVec g) : Int :=
  finSum g (fun i => ℓ.a i * x.u i + ℓ.b i * x.v i)

/-- Standard symplectic Riemann / intersection form `E_g : Lambda_g x Lambda_g -> Z`. -/
def riemannForm (g : Nat) (x y : LatticeVec g) : Int :=
  finSum g (fun i => x.u i * y.v i - x.v i * y.u i)

/-- Principal polarization lattice map `phi_E : Lambda_g -> Lambda_g^vee`,
satisfying `dualEval g (polMap g y) x = riemannForm g x y`. -/
def polMap (g : Nat) (y : LatticeVec g) : DualVec g :=
  ⟨fun i => y.v i, fun i => -y.u i⟩

/-- Explicit inverse `phi_E^{-1} : Lambda_g^vee -> Lambda_g` witnessing unimodularity. -/
def polInv (g : Nat) (ℓ : DualVec g) : LatticeVec g :=
  ⟨fun i => -ℓ.b i, fun i => ℓ.a i⟩

/-- Congruence modulo `n * Lambda_g` defining equality in the `n`-torsion group `X[n] ~= Lambda_g / n*Lambda_g`. -/
def LatticeCong (g n : Nat) (x y : LatticeVec g) : Prop :=
  ∀ i : Fin g,
    (x.u i - y.u i) % Int.ofNat n = 0 ∧
    (x.v i - y.v i) % Int.ofNat n = 0

/-- Canonical Weil pairing `e_n : X[n] x X^vee[n] -> Z / nZ ~= mu_n`
(in additive log coordinates `k mod n <-> exp(2*pi*i*k/n)`). -/
def canonicalWeil (g n : Nat) (x : LatticeVec g) (ℓ : DualVec g) : Int :=
  (dualEval g ℓ x) % Int.ofNat n

/-- `lambda`-twisted Weil pairing `e_n^lambda(x, y) = e_n(x, lambda(y))` on `X[n] x X[n]`. -/
def twistedWeil (g n : Nat) (x y : LatticeVec g) : Int :=
  canonicalWeil g n x (polMap g y)

/-- Exponential of the Riemann form on `(1/n)Lambda_g` in additive coordinates `Z / nZ ~= mu_n`:
`n * E_g(x/n, y/n) = E_g(x, y) / n`, i.e. `E_g(x, y) mod n`. -/
def expRiemannOnNTorsion (g n : Nat) (x y : LatticeVec g) : Int :=
  (riemannForm g x y) % Int.ofNat n

/-- Symplectic endomorphism `T in Sp(2g, Z)` preserving the Riemann / intersection form. -/
structure SymplecticEndo (g : Nat) where
  toFun : LatticeVec g → LatticeVec g
  preserves_form : ∀ x y : LatticeVec g, riemannForm g (toFun x) (toFun y) = riemannForm g x y

/-- Non-trivial shear matrix `[[1, 1], [0, 1]] in Sp(2, Z)`. -/
def sp2Shear : SymplecticEndo 1 where
  toFun := fun x => ⟨fun i => x.u i + x.v i, fun i => x.v i⟩
  preserves_form := by
    intro x y
    dsimp [riemannForm, finSum]
    rw [Int.add_mul, Int.mul_add]
    have hcomm : x.v ⟨0, by decide⟩ * y.v ⟨0, by decide⟩ =
                 x.v ⟨0, by decide⟩ * y.v ⟨0, by decide⟩ := rfl
    omega

/-- Polarized alternating form of elementary divisor type `d : Fin g -> Int`. -/
def polarizedForm (g : Nat) (d : Fin g → Int) (x y : LatticeVec g) : Int :=
  finSum g (fun i => d i * (x.u i * y.v i - x.v i * y.u i))

/-- Induced Weil pairing for a general polarization of type `d` at level `n`. -/
def polarizedWeil (g : Nat) (d : Fin g → Int) (n : Nat) (x y : LatticeVec g) : Int :=
  (polarizedForm g d x y) % Int.ofNat n

theorem main :
    -- (1) Symplectic Riemann / intersection form properties and unimodularity of the principal polarization
    ((∀ (g : Nat) (x y : LatticeVec g),
        riemannForm g x x = 0 ∧
        riemannForm g x y = -riemannForm g y x) ∧
     (∀ (g : Nat) (x₁ x₂ y : LatticeVec g) (c : Int),
        riemannForm g (lAdd x₁ x₂) y = riemannForm g x₁ y + riemannForm g x₂ y ∧
        riemannForm g (lSmul c x₁) y = c * riemannForm g x₁ y) ∧
     (∀ (g : Nat) (i j : Fin g),
        riemannForm g (basisE g i) (basisF g j) = (if i = j then 1 else 0) ∧
        riemannForm g (basisE g i) (basisE g j) = 0 ∧
        riemannForm g (basisF g i) (basisF g j) = 0) ∧
     (∀ (g : Nat) (y : LatticeVec g) (ℓ : DualVec g) (x : LatticeVec g),
        dualEval g (polMap g y) x = riemannForm g x y ∧
        polInv g (polMap g y) = y ∧
        polMap g (polInv g ℓ) = ℓ)) ∧
    -- (2) Twisted Weil pairing = exponential of Riemann form on (1/n)Lambda, trivial on Lambda,
    --     well-defined on X[n] x X[n], alternating, bilinear, and strictly non-degenerate for all n >= 1
    ((∀ (g n : Nat) (x y : LatticeVec g),
        twistedWeil g n x y = expRiemannOnNTorsion g n x y ∧
        twistedWeil g 1 x y = 0 ∧
        twistedWeil g n (lSmul (Int.ofNat n) x) y = 0 ∧
        twistedWeil g n x x = 0) ∧
     (∀ (g n : Nat) (x x' y y' : LatticeVec g),
        0 < n → LatticeCong g n x x' → LatticeCong g n y y' →
        twistedWeil g n x y = twistedWeil g n x' y') ∧
     (∀ (g n : Nat) (x₁ x₂ y : LatticeVec g),
        0 < n →
        twistedWeil g n (lAdd x₁ x₂) y =
          (twistedWeil g n x₁ y + twistedWeil g n x₂ y) % Int.ofNat n ∧
        (twistedWeil g n x₁ y + twistedWeil g n y x₁) % Int.ofNat n = 0) ∧
     (∀ (g n : Nat) (x : LatticeVec g),
        0 < n →
        ((∀ y : LatticeVec g, twistedWeil g n x y = 0) ↔ LatticeCong g n x (lZero g)))) ∧
    -- (3) Tate-module level compatibility: e_{mn}^lambda(P, Q)^m = e_n^lambda(mP, mQ)
    (∀ (g m n : Nat) (x y : LatticeVec g),
        0 < m → 0 < n →
        (Int.ofNat m * twistedWeil g (m * n) x y) % Int.ofNat (m * n) =
        Int.ofNat m * twistedWeil g n x y) ∧
    -- (4) Simultaneous Sp(2g, Z) invariance of all pairings, with explicit non-trivial Sp(2, Z) shear witness
    ((∀ (g n : Nat) (T : SymplecticEndo g) (x y : LatticeVec g),
        twistedWeil g n (T.toFun x) (T.toFun y) = twistedWeil g n x y) ∧
     (sp2Shear.toFun (basisF 1 ⟨0, by decide⟩) ≠ basisF 1 ⟨0, by decide⟩)) ∧
    -- (5) Sharpness: non-principal polarization of type d = (2) on g = 1 is degenerate on X[2]
    (¬ LatticeCong 1 2 (basisE 1 ⟨0, by decide⟩) (lZero 1) ∧
     ∀ y : LatticeVec 1, polarizedWeil 1 (fun _ => 2) 2 (basisE 1 ⟨0, by decide⟩) y = 0) := by
  sorry

end OMA.S_mo_77876
