import Mathlib

/-!
# `Sp(4)` Schubert Variety `X_{s₁s₂s₁}`: `P_{x,y}(1) = 1` Yet `ℂ²/{±1}` Singularity

Source: https://mathoverflow.net/q/500059
- Question body: asks for the flag variety of `Sp(6)` whether the conormal bundle to `X_v`
  lies in the singular support of `IC(X_w)` (`v ≠ w`) iff `P_{v,w}(1) > 1`.
- Comment `[1]` on the question: notes that already in `Sp(4)` there is a case where
  `P_{x,y}(1) = 1` yet the conormal bundle of `X_x` appears in the singular support of
  `IC(X_y)`, occurring for the unique non-smooth Schubert variety along its singular locus,
  where the transverse singularity is `ℂ² / {±1}`.

What is formalized:
1. Weyl group `W(C_2) ≅ D_4` (order `8`, simple reflections `s` short and `t` long,
   `s t s t = t s t s`) with Bruhat order `bruhatLE` and length `len`:
   - In the Hecke algebra `H(W(C_2))` over `ℤ[v, v⁻¹]` (`AddMonoidAlgebra ℤ ℤ`), the
     Kazhdan-Lusztig elements `C_w = v^{-len w} ∑_{x ≤ w} T_x` (corresponding to constant
     Kazhdan-Lusztig polynomials `P_{x,w}(q) = 1` for all `x ≤ w`, and `0` otherwise)
     form a `ℤ[v, v⁻¹]`-basis satisfying the exact defining Kazhdan-Lusztig conditions:
     - `bar(C_w) = C_w` for all `w ∈ W(C_2)` (under the Kazhdan-Lusztig involution
       `v ↦ v⁻¹`, `T_w ↦ T_{w⁻¹}⁻¹`).
     - `C_w = T_w * v^{-len w} + ∑_{x < w} v^{-len w} * P_{x,w}(v²) * T_x` with
       `P_{x,w} = 1` (strictly lower degree than `(len w - len x)/2` whenever `x < w`).
   - In particular, `P_{x,w}(1) = 1` for every `x ≤ w` in `W(C_2)` (including `x = e, s`
     and `w = s t s`), so `P_{x,w}(1) > 1` never occurs in `Sp(4)`.
   - Moreover, `s t s` is rationally smooth at `s` and `e`: the number of reflections
     `r ∈ {s, t, sts, tst}` with `r * x ≤ s t s` equals `len (s t s) = 3`.
2. Symplectic flag variety `Sp(4)/B` over any field `k` with `(2 : k) ≠ 0`:
   - With the standard symplectic form `J = !![0,0,0,1; 0,0,1,0; 0,-1,0,0; -1,0,0,0]` and
     reference isotropic 2-plane `E_2 = span {e_0, e_1}`, the Schubert divisor condition
     `P ∩ E_2 ≠ 0` (`det(P_{2,3}) = 0`) holds on the Weyl-group permutation flags
     `w(E_2)` iff `w ≤ s t s` (exactly the 6 elements excluding `t s t` and `w_0`).
   - On the opposite unipotent affine chart around `e` (`v = ![1, a, b, c]`,
     `w = ![0, 1, x, y]` with Lagrangian relation `b = y + a * x`), the Schubert divisor
     equation `v 2 * w 3 - v 3 * w 2 = 0` is equivalent via the polynomial automorphism
     `(a, x, y, c) ↦ (a, x, c - a * y, y)` to the hypersurface `u^2 = p * q` in `k^4`,
     with singular locus `{p = q = u = 0}` equal to the affine chart of `X_s`
     (`v = ![1, a, 0, 0]`, `w = ![0, 1, 0, 0]`).
   - Over any field `k` with `(2 : k) ≠ 0`, the coordinate ring `k[p, q, u] / (u^2 - p * q)`
     is `k`-algebra isomorphic to the `±1`-invariant subring `k[X_0, X_1]^{±1}` (the exact
     coordinate ring of `𝔸² / {±1}`), and its maximal ideal at the origin `m = (p, q, u)`
     has Zariski cotangent dimension `dim_k (m / m^2) = 3 > 2` (singular!).

What is NOT formalized:
- `Sp(6)` flag variety computations, microlocal / characteristic-cycle definitions of
  singular support for `IC` sheaves, and the equivalence between `ℂ²/{±1}` singularity
  and presence of the conormal bundle in `SS(IC(X_{sts}))` (which holds by standard
  microlocal geometry for the surface `A_1` singularity).

Credit: @yhay81
-/

namespace OMA.S_mo_500059

open scoped Matrix

/-- The 8 elements of the Weyl group `W(C_2) ≅ D_4`:
    `0 = e`, `1 = s`, `2 = t`, `3 = st`, `4 = ts`, `5 = sts`, `6 = tst`, `7 = stst`. -/
abbrev W : Type := Fin 8

/-- Length function on `W(C_2)`. -/
def wLen : W → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 2
  | 4 => 2
  | 5 => 3
  | 6 => 3
  | 7 => 4

/-- Left multiplication by the short simple reflection `s`. -/
def mulS : W → W
  | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4 | 6 => 7 | 7 => 6

/-- Left multiplication by the long simple reflection `t`. -/
def mulT : W → W
  | 0 => 2 | 1 => 4 | 2 => 0 | 3 => 6 | 4 => 1 | 5 => 7 | 6 => 3 | 7 => 5

/-- Multiplication table of `W(C_2)`. -/
def wMul : W → W → W
  | 0, y => y
  | 1, y => mulS y
  | 2, y => mulT y
  | 3, y => mulS (mulT y)
  | 4, y => mulT (mulS y)
  | 5, y => mulS (mulT (mulS y))
  | 6, y => mulT (mulS (mulT y))
  | 7, y => mulS (mulT (mulS (mulT y)))

/-- The 4 reflections `{s, t, sts, tst}` in `W(C_2)`. -/
def isRefl (r : W) : Bool :=
  r == 1 || r == 2 || r == 5 || r == 6

/-- Bruhat order `x ≤ y` on `W(C_2)`. -/
def bruhatLE (x y : W) : Bool :=
  match y with
  | 0 => x == 0
  | 1 => x == 0 || x == 1
  | 2 => x == 0 || x == 2
  | 3 => x == 0 || x == 1 || x == 2 || x == 3
  | 4 => x == 0 || x == 1 || x == 2 || x == 4
  | 5 => x != 6 && x != 7
  | 6 => x != 5 && x != 7
  | 7 => true

/-- Laurent polynomial ring `ℤ[v, v⁻¹]`. -/
abbrev LPoly : Type := AddMonoidAlgebra ℤ ℤ

/-- Laurent monomial `v^n`. -/
noncomputable def vPow (n : ℤ) : LPoly := AddMonoidAlgebra.single n 1

/-- Bar involution `v ↦ v⁻¹` on `ℤ[v, v⁻¹]`. -/
noncomputable def barL : LPoly →+* LPoly :=
  AddMonoidAlgebra.mapDomainRingHom ℤ (AddEquiv.neg ℤ).toAddMonoidHom

/-- The Hecke algebra `H(W(C_2))` as free `LPoly`-module `W → LPoly`. -/
abbrev Hecke : Type := W → LPoly

/-- Standard basis element `T_w`. -/
noncomputable def T (w : W) : Hecke := fun x => if x = w then 1 else 0

/-- Left multiplication by `T_s` (`T_s^2 = v^2 + (v^2 - 1) T_s`). -/
noncomputable def lmulS (h : Hecke) : Hecke :=
  fun x =>
    if wLen (mulS x) < wLen x then
      h (mulS x) + (vPow 2 - 1) * h x
    else
      vPow 2 * h (mulS x)

/-- Left multiplication by `T_t` (`T_t^2 = v^2 + (v^2 - 1) T_t`). -/
noncomputable def lmulT (h : Hecke) : Hecke :=
  fun x =>
    if wLen (mulT x) < wLen x then
      h (mulT x) + (vPow 2 - 1) * h x
    else
      vPow 2 * h (mulT x)

/-- Left multiplication by `T_s⁻¹ = v⁻² T_s + (v⁻² - 1)`. -/
noncomputable def lmulSInv (h : Hecke) : Hecke :=
  fun x => vPow (-2) * lmulS h x + (vPow (-2) - 1) * h x

/-- Left multiplication by `T_t⁻¹ = v⁻² T_t + (v⁻² - 1)`. -/
noncomputable def lmulTInv (h : Hecke) : Hecke :=
  fun x => vPow (-2) * lmulT h x + (vPow (-2) - 1) * h x

/-- The Kazhdan-Lusztig bar involution on `H(W(C_2))` sending `v ↦ v⁻¹`, `T_s ↦ T_s⁻¹`,
    `T_t ↦ T_t⁻¹`. -/
noncomputable def barH (h : Hecke) : Hecke :=
  barL (h 0) • T 0 +
  barL (h 1) • lmulSInv (T 0) +
  barL (h 2) • lmulTInv (T 0) +
  barL (h 3) • lmulSInv (lmulTInv (T 0)) +
  barL (h 4) • lmulTInv (lmulSInv (T 0)) +
  barL (h 5) • lmulSInv (lmulTInv (lmulSInv (T 0))) +
  barL (h 6) • lmulTInv (lmulSInv (lmulTInv (T 0))) +
  barL (h 7) • lmulSInv (lmulTInv (lmulSInv (lmulTInv (T 0))))

/-- Candidate Kazhdan-Lusztig basis element `C_w = v^{-len w} ∑_{x ≤ w} T_x`
    (corresponding to `P_{x,w}(q) = 1` for all `x ≤ w`). -/
noncomputable def klC (w : W) : Hecke :=
  fun x => if bruhatLE x w then vPow (-(wLen w : ℤ)) else 0

/-- Standard symplectic matrix `J` on `k^4`. -/
def sympJ (k : Type) [CommRing k] : Matrix (Fin 4) (Fin 4) k :=
  !![0, 0, 0, 1; 0, 0, 1, 0; 0, -1, 0, 0; -1, 0, 0, 0]

/-- Permutation image of a basis index `i : Fin 4` under `w ∈ W(C_2)` (signed permutations
    preserving `{0, 3}` and `{1, 2}`): `s = (0,1)(2,3)`, `t = (1,2)`. -/
def wPerm : W → Fin 4 → Fin 4
  | 0, i => i
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 3 | 1, 3 => 2
  | 2, 0 => 0 | 2, 1 => 2 | 2, 2 => 1 | 2, 3 => 3
  | 3, i => wPerm 1 (wPerm 2 i)
  | 4, i => wPerm 2 (wPerm 1 i)
  | 5, i => wPerm 1 (wPerm 2 (wPerm 1 i))
  | 6, i => wPerm 2 (wPerm 1 (wPerm 2 i))
  | 7, i => wPerm 1 (wPerm 2 (wPerm 1 (wPerm 2 i)))

/-- Coordinate ring `k[p, q, u] / (u^2 - p * q)` of the `A_1` surface singularity. -/
noncomputable abbrev A1Ideal (k : Type) [CommRing k] : Ideal (MvPolynomial (Fin 3) k) :=
  Ideal.span {MvPolynomial.X 2 ^ 2 - MvPolynomial.X 0 * MvPolynomial.X 1}

/-- The `±1`-invariant subring of `k[X_0, X_1]` (all polynomials with only even-degree terms). -/
def invSubalg (k : Type) [CommRing k] : Subalgebra k (MvPolynomial (Fin 2) k) where
  carrier := { f | MvPolynomial.aeval (fun i : Fin 2 => -(MvPolynomial.X i)) f = f }
  mul_mem' ha hb := by rw [Set.mem_ofPred_eq, map_mul, ha, hb]
  one_mem' := by rw [Set.mem_ofPred_eq, map_one]
  add_mem' ha hb := by rw [Set.mem_ofPred_eq, map_add, ha, hb]
  zero_mem' := by rw [Set.mem_ofPred_eq, map_zero]
  algebraMap_mem' c := by rw [Set.mem_ofPred_eq, AlgHom.commutes]

/-- Maximal ideal at the origin `m = (p, q, u)` inside `k[p, q, u] / (u^2 - p * q)`. -/
noncomputable def originMax (k : Type) [CommRing k] :
    Ideal (MvPolynomial (Fin 3) k ⧸ A1Ideal k) :=
  Ideal.map (Ideal.Quotient.mk (A1Ideal k))
    (Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2})

theorem main :
    (∀ w : W, barH (klC w) = klC w) ∧
    (∀ w x : W,
      (x = w → klC w x = vPow (-(wLen w : ℤ))) ∧
      (x ≠ w → bruhatLE x w = true →
        klC w x = vPow (-(wLen w : ℤ)) ∧ 0 < (wLen w - wLen x)) ∧
      (bruhatLE x w = false → klC w x = 0)) ∧
    ((Finset.univ.filter fun r : W => isRefl r && bruhatLE (wMul r 1) 5).card = wLen 5 ∧
     (Finset.univ.filter fun r : W => isRefl r && bruhatLE (wMul r 0) 5).card = wLen 5) ∧
    (∀ (k : Type) [Field k],
      (sympJ k)ᵀ = -sympJ k ∧
      (∀ w : W,
        (∃ a b : k, (a ≠ 0 ∨ b ≠ 0) ∧
          a * (if wPerm w 0 = 2 then 1 else 0) +
          b * (if wPerm w 1 = 2 then 1 else 0) = 0 ∧
          a * (if wPerm w 0 = 3 then 1 else 0) +
          b * (if wPerm w 1 = 3 then 1 else 0) = 0) ↔
        bruhatLE w 5 = true) ∧
      (∀ a x y c : k,
        let v : Fin 4 → k := ![1, a, y + a * x, c]
        let w : Fin 4 → k := ![0, 1, x, y]
        dotProduct v (sympJ k *ᵥ w) = 0 ∧
        (v 2 * w 3 - v 3 * w 2 = 0 ↔ y ^ 2 = x * (c - a * y))) ∧
      ((2 : k) ≠ 0 → ∀ a p q u : k,
        let x := p
        let y := u
        let c := q + a * u
        let v : Fin 4 → k := ![1, a, y + a * x, c]
        let w : Fin 4 → k := ![0, 1, x, y]
        (v 2 * w 3 - v 3 * w 2 = 0 ↔ u ^ 2 = p * q) ∧
        ((u ^ 2 - p * q = 0 ∧ 2 * u = 0 ∧ -q = 0 ∧ -p = 0) ↔
          (p = 0 ∧ q = 0 ∧ u = 0)) ∧
        (p = 0 ∧ q = 0 ∧ u = 0 → v = ![1, a, 0, 0] ∧ w = ![0, 1, 0, 0]))) ∧
    (∀ (k : Type) [Field k], (2 : k) ≠ 0 →
      Nonempty ((MvPolynomial (Fin 3) k ⧸ A1Ideal k) ≃ₐ[k] invSubalg k) ∧
      Module.finrank k (originMax k ⧸ (originMax k • (⊤ : Submodule (MvPolynomial (Fin 3) k ⧸ A1Ideal k) (originMax k)))) = 3) := by
  sorry

end OMA.S_mo_500059
