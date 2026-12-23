import OMAStatements.S_mo_497842

/-!
# Disproof of MathOverflow 497842 (Question 1)

We construct a smooth (connected, commutative) unipotent algebraic group `G₀` over `ℤ` of relative
dimension `n = 2` such that, for `p = 2` and `k = 𝔽₂`, the representation type of the constant
group scheme `G₀(k)` strictly disagrees with (and in fact strictly exceeds) that of the first
Frobenius kernel `(G₀)₁` of `(G₀)_k`.

Explicitly, `G₀ = Spec ℤ[x, y]` is the central extension `0 → 𝔾_a → G₀ → 𝔾_a → 0` over `ℤ` defined
by the symmetric polynomial 2-cocycle
`P(u, v) = u v - 2 u³ v - 3 u² v² - 2 u v³ = (((u + v)² - u² - v²) - ((u + v)⁴ - u⁴ - v⁴)) / 2`
(an integral lift of the Artin-Schreier pullback of the length-2 Witt group `W₂`). Over `k = 𝔽₂`:
* `P(a, b) = a b + a² b² = 0` for all `a, b ∈ 𝔽₂`, so `G₀(𝔽₂) ≅ C₂ × C₂` (the Klein four-group),
  which admits indecomposable Heller-Reiner string modules of every odd dimension `2 m + 1` over
  `AlgebraicClosure 𝔽₂` and therefore does not have finite representation type (its representation
  type is `.tame`).
* Modulo `(x², y²)`, the term `x² ⊗ x²` vanishes and `P(x ⊗ 1, 1 ⊗ x)` reduces to the Witt cocycle
  `x ⊗ x`, so `(G₀)₁ ≅ (W₂)₁` has distribution algebra `Dist((G₀)₁_K) ≅ K[T] / (T⁴)`, whose only
  indecomposable finite-dimensional modules are the four nilpotent Jordan blocks of dimensions
  `1, 2, 3, 4`; hence `(G₀)₁` has representation type `.finite`.
-/

namespace DisproofMo497842

open scoped TensorProduct
open OMA.S_mo_497842 MvPolynomial

/-! ### Section 1: The smooth 2-dimensional commutative unipotent group scheme `G₀` over `ℤ` -/

abbrev A0 : Type := MvPolynomial (Fin 2) ℤ

noncomputable def x0 : A0 := X 0
noncomputable def y0 : A0 := X 1

/-- Symmetric polynomial 2-cocycle
`P(u, v) = u v - 2 u³ v - 3 u² v² - 2 u v³ = (((u + v)² - u² - v²) - ((u + v)⁴ - u⁴ - v⁴)) / 2`.
Over `𝔽₂`, `P(u, v) = u v + u² v²` vanishes identically on `𝔽₂ × 𝔽₂` (since `u² = u` on `𝔽₂`),
while modulo `(u², v²)` it reduces to the Witt 2-cocycle `u v`. -/
def cocycle {R : Type*} [CommRing R] (u v : R) : R :=
  u * v - 2 * u ^ 3 * v - 3 * u ^ 2 * v ^ 2 - 2 * u * v ^ 3

lemma map_cocycle_alg {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (u v : A) :
    f (cocycle u v) = cocycle (f u) (f v) := by
  simp [cocycle, map_ofNat]

lemma cocycle_zero_left {R : Type*} [CommRing R] (a : R) : cocycle 0 a = 0 := by
  unfold cocycle; ring

lemma cocycle_zero_right {R : Type*} [CommRing R] (a : R) : cocycle a 0 = 0 := by
  unfold cocycle; ring

lemma cocycle_neg_left {R : Type*} [CommRing R] (a : R) : cocycle (-a) a = -a ^ 2 + a ^ 4 := by
  unfold cocycle; ring

lemma cocycle_neg_right {R : Type*} [CommRing R] (a : R) : cocycle a (-a) = -a ^ 2 + a ^ 4 := by
  unfold cocycle; ring

noncomputable def gComul : A0 →ₐ[ℤ] A0 ⊗[ℤ] A0 :=
  aeval ![x0 ⊗ₜ[ℤ] 1 + 1 ⊗ₜ[ℤ] x0,
    y0 ⊗ₜ[ℤ] 1 + 1 ⊗ₜ[ℤ] y0 + cocycle (x0 ⊗ₜ[ℤ] (1 : A0)) ((1 : A0) ⊗ₜ[ℤ] x0)]

noncomputable def gCounit : A0 →ₐ[ℤ] ℤ :=
  aeval ![0, 0]

noncomputable def gAntipode : A0 →ₐ[ℤ] A0 :=
  aeval ![-x0, -y0 + x0 ^ 2 - x0 ^ 4]

noncomputable def G0 : AffineGroupSchemeOverZ A0 where
  comul := gComul
  counit := gCounit
  antipode := gAntipode
  coassoc := by
    apply MvPolynomial.algHom_ext
    intro i
    let fL := (Algebra.TensorProduct.assoc ℤ ℤ ℤ A0 A0 A0).toAlgHom.comp
      (Algebra.TensorProduct.map gComul (AlgHom.id ℤ A0))
    let fR := Algebra.TensorProduct.map (AlgHom.id ℤ A0) gComul
    let t : A0 → A0 → A0 → A0 ⊗[ℤ] (A0 ⊗[ℤ] A0) := fun a b c => a ⊗ₜ[ℤ] (b ⊗ₜ[ℤ] c)
    have hfl : ∀ a c : A0, fL (a ⊗ₜ[ℤ] c) =
        (Algebra.TensorProduct.assoc ℤ ℤ ℤ A0 A0 A0) (gComul a ⊗ₜ[ℤ] c) := fun _ _ => rfl
    have hfr : ∀ a c : A0, fR (a ⊗ₜ[ℤ] c) = a ⊗ₜ[ℤ] gComul c := fun _ _ => rfl
    have hgx : gComul x0 = x0 ⊗ₜ[ℤ] 1 + 1 ⊗ₜ[ℤ] x0 := aeval_X _ 0
    have hgx2 : gComul (x0 ^ 2) =
        (x0 ^ 2) ⊗ₜ[ℤ] 1 + (2 : ℤ) • (x0 ⊗ₜ[ℤ] x0) + 1 ⊗ₜ[ℤ] (x0 ^ 2) := by
      rw [sq, map_mul, hgx]
      simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
        two_zsmul]
      simp only [← sq]
      abel
    have hgx3 : gComul (x0 ^ 3) =
        (x0 ^ 3) ⊗ₜ[ℤ] 1 + (3 : ℤ) • ((x0 ^ 2) ⊗ₜ[ℤ] x0) +
          (3 : ℤ) • (x0 ⊗ₜ[ℤ] (x0 ^ 2)) + 1 ⊗ₜ[ℤ] (x0 ^ 3) := by
      rw [pow_succ, map_mul, hgx2, hgx]
      have hx3 : x0 ^ 2 * x0 = x0 ^ 3 := by ring
      have h3z : ∀ z : A0 ⊗[ℤ] A0, (3 : ℤ) • z = (2 : ℤ) • z + z := fun z => by
        rw [show (3 : ℤ) = 2 + 1 by rfl, add_zsmul, one_zsmul]
      simp only [h3z, two_zsmul, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        one_mul, hx3]
      simp only [← sq]
      abel
    have hgy : gComul y0 = y0 ⊗ₜ[ℤ] 1 + 1 ⊗ₜ[ℤ] y0 + x0 ⊗ₜ[ℤ] x0 -
        ((2 : ℤ) • ((x0 ^ 3) ⊗ₜ[ℤ] x0)) - ((3 : ℤ) • ((x0 ^ 2) ⊗ₜ[ℤ] (x0 ^ 2))) -
        ((2 : ℤ) • (x0 ⊗ₜ[ℤ] (x0 ^ 3))) := by
      change aeval _ (X 1) = _; rw [aeval_X]
      dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero, cocycle]
      simp only [Algebra.TensorProduct.tmul_pow, one_pow, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, one_mul, mul_assoc]
      have hz2 : ∀ z : A0 ⊗[ℤ] A0, (2 : A0 ⊗[ℤ] A0) * z = (2 : ℤ) • z := fun z => by
        rw [zsmul_eq_mul]; rfl
      have hz3 : ∀ z : A0 ⊗[ℤ] A0, (3 : A0 ⊗[ℤ] A0) * z = (3 : ℤ) • z := fun z => by
        rw [zsmul_eq_mul]; rfl
      rw [hz2, hz3, hz2, add_sub_assoc]; abel
    fin_cases i
    · change fL (gComul x0) = fR (gComul x0)
      rw [hgx, map_add, map_add, hfl, hfl, hfr, hfr, hgx, map_one]
      simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add]
      exact add_assoc (t x0 1 1) (t 1 x0 1) (t 1 1 x0)
    · change fL (gComul y0) = fR (gComul y0)
      let Q : A0 ⊗[ℤ] A0 :=
        ((x0 ^ 3) ⊗ₜ[ℤ] x0 + (x0 ^ 3) ⊗ₜ[ℤ] x0) +
        ((x0 ^ 2) ⊗ₜ[ℤ] (x0 ^ 2) + (x0 ^ 2) ⊗ₜ[ℤ] (x0 ^ 2) + (x0 ^ 2) ⊗ₜ[ℤ] (x0 ^ 2)) +
        (x0 ⊗ₜ[ℤ] (x0 ^ 3) + x0 ⊗ₜ[ℤ] (x0 ^ 3))
      let S : A0 ⊗[ℤ] A0 := y0 ⊗ₜ[ℤ] 1 + 1 ⊗ₜ[ℤ] y0 + x0 ⊗ₜ[ℤ] x0
      have h2z : ∀ z : A0 ⊗[ℤ] A0, (2 : ℤ) • z = z + z := two_zsmul
      have h3z : ∀ z : A0 ⊗[ℤ] A0, (3 : ℤ) • z = z + z + z := fun z => by
        rw [show (3 : ℤ) = 2 + 1 by rfl, add_zsmul, two_zsmul, one_zsmul]
      have hgyQ : gComul y0 + Q = S := by
        rw [hgy]; dsimp only [Q, S]; simp only [h2z, h3z]; abel
      have h11 : gComul 1 = (1 : A0) ⊗ₜ[ℤ] 1 := map_one gComul
      let asc := Algebra.TensorProduct.assoc ℤ ℤ ℤ A0 A0 A0
      let fR0 : A0 ⊗[ℤ] A0 →+ A0 ⊗[ℤ] (A0 ⊗[ℤ] A0) := fR.toRingHom.toAddMonoidHom
      have hfr0 : ∀ a c : A0, fR0 (a ⊗ₜ[ℤ] c) = a ⊗ₜ[ℤ] gComul c := fun _ _ => rfl
      let r1 : A0 ⊗[ℤ] A0 → A0 ⊗[ℤ] (A0 ⊗[ℤ] A0) := fun z => 1 ⊗ₜ[ℤ] z
      have hQ : fL Q + asc (Q ⊗ₜ[ℤ] 1) = fR0 Q + r1 Q := by
        dsimp only [Q, asc, r1]
        simp only [map_add, hfl, hfr0, hgx, hgx2, hgx3, h2z, h3z,
          TensorProduct.add_tmul, TensorProduct.tmul_add, Algebra.TensorProduct.assoc_tmul]
        ac_rfl
      have hL : fL (gComul y0) + (fL Q + asc (Q ⊗ₜ[ℤ] 1)) =
          asc (S ⊗ₜ[ℤ] 1) + (fL (1 ⊗ₜ[ℤ] y0) + fL (x0 ⊗ₜ[ℤ] x0)) := by
        rw [← add_assoc, ← map_add, hgyQ]
        have hS : fL S = asc (gComul y0 ⊗ₜ[ℤ] 1) + (fL (1 ⊗ₜ[ℤ] y0) + fL (x0 ⊗ₜ[ℤ] x0)) := by
          dsimp only [S, asc]; rw [map_add, map_add, hfl, add_assoc]
        rw [hS, add_right_comm, ← map_add, ← TensorProduct.add_tmul, hgyQ]
      have hR : fR0 (gComul y0) + (fR0 Q + r1 Q) =
          fR0 (y0 ⊗ₜ[ℤ] 1) + (r1 S + fR0 (x0 ⊗ₜ[ℤ] x0)) := by
        rw [← add_assoc, ← map_add, hgyQ]
        have hS : fR0 S = fR0 (y0 ⊗ₜ[ℤ] 1) + (r1 (gComul y0) + fR0 (x0 ⊗ₜ[ℤ] x0)) := by
          dsimp only [S, r1]; rw [map_add, map_add, hfr0 1 y0, add_assoc]
        rw [hS]
        have htm : r1 (gComul y0) + r1 Q = r1 S := by
          dsimp only [r1]; rw [← TensorProduct.tmul_add, hgyQ]
        rw [← htm]; ac_rfl
      have hP : asc (S ⊗ₜ[ℤ] 1) + (fL (1 ⊗ₜ[ℤ] y0) + fL (x0 ⊗ₜ[ℤ] x0)) =
          fR0 (y0 ⊗ₜ[ℤ] 1) + (r1 S + fR0 (x0 ⊗ₜ[ℤ] x0)) := by
        dsimp only [S, asc, r1]
        simp only [map_add, hfl, hfr0, hgx, h11, TensorProduct.add_tmul, TensorProduct.tmul_add,
          Algebra.TensorProduct.assoc_tmul]
        ac_rfl
      change fL (gComul y0) = fR0 (gComul y0)
      exact add_right_cancel (b := fL Q + asc (Q ⊗ₜ[ℤ] 1))
        ((hL.trans (hP.trans hR.symm)).trans (congr_arg (fun z => fR0 (gComul y0) + z) hQ.symm))
  left_counit := by
    apply MvPolynomial.algHom_ext
    intro i
    let f := (Algebra.TensorProduct.lid ℤ A0).toAlgHom.comp
      (Algebra.TensorProduct.map gCounit (AlgHom.id ℤ A0))
    fin_cases i
    · change f (gComul x0) = x0
      have : gComul x0 = x0 ⊗ₜ[ℤ] 1 + 1 ⊗ₜ[ℤ] x0 := by simp [gComul, x0]
      rw [this]; simp [f, gCounit, x0]
    · change f (gComul y0) = y0
      have : gComul y0 = y0 ⊗ₜ[ℤ] 1 + 1 ⊗ₜ[ℤ] y0 + cocycle (x0 ⊗ₜ[ℤ] 1) (1 ⊗ₜ[ℤ] x0) := by
        simp [gComul, y0]
      rw [this, map_add, map_add, map_cocycle_alg f]
      simp [f, gCounit, x0, y0, cocycle_zero_left]
  right_counit := by
    apply MvPolynomial.algHom_ext
    intro i
    let f := (Algebra.TensorProduct.rid ℤ ℤ A0).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id ℤ A0) gCounit)
    fin_cases i
    · change f (gComul x0) = x0
      have : gComul x0 = x0 ⊗ₜ[ℤ] 1 + 1 ⊗ₜ[ℤ] x0 := by simp [gComul, x0]
      rw [this]; simp [f, gCounit, x0]
    · change f (gComul y0) = y0
      have : gComul y0 = y0 ⊗ₜ[ℤ] 1 + 1 ⊗ₜ[ℤ] y0 + cocycle (x0 ⊗ₜ[ℤ] 1) (1 ⊗ₜ[ℤ] x0) := by
        simp [gComul, y0]
      rw [this, map_add, map_add, map_cocycle_alg f]
      simp [f, gCounit, x0, y0, cocycle_zero_right]
  left_antipode := by
    apply MvPolynomial.algHom_ext
    intro i
    let f := (mulAlgHomZ A0).comp (Algebra.TensorProduct.map gAntipode (AlgHom.id ℤ A0))
    fin_cases i
    · change f (gComul x0) = algebraMap ℤ A0 (gCounit x0)
      have : gComul x0 = x0 ⊗ₜ[ℤ] 1 + 1 ⊗ₜ[ℤ] x0 := by simp [gComul, x0]
      have ha : gAntipode x0 = -x0 := by simp [gAntipode, x0]
      have hc : gCounit x0 = 0 := by simp [gCounit, x0]
      rw [this, hc, map_zero, map_add]
      change gAntipode x0 * 1 + gAntipode 1 * x0 = 0
      rw [ha, map_one]; ring
    · change f (gComul y0) = algebraMap ℤ A0 (gCounit y0)
      have : gComul y0 = y0 ⊗ₜ[ℤ] 1 + 1 ⊗ₜ[ℤ] y0 + cocycle (x0 ⊗ₜ[ℤ] 1) (1 ⊗ₜ[ℤ] x0) := by
        simp [gComul, y0]
      rw [this, map_add, map_add, map_cocycle_alg f]
      have hx1 : f (x0 ⊗ₜ[ℤ] 1) = -x0 := by change gAntipode x0 * 1 = -x0; simp [gAntipode, x0]
      have hx2 : f (1 ⊗ₜ[ℤ] x0) = x0 := by change gAntipode 1 * x0 = x0; rw [map_one, one_mul]
      have hy1 : f (y0 ⊗ₜ[ℤ] 1) = -y0 + x0 ^ 2 - x0 ^ 4 := by
        change gAntipode y0 * 1 = _; simp [gAntipode, y0]
      have hy2 : f (1 ⊗ₜ[ℤ] y0) = y0 := by change gAntipode 1 * y0 = y0; rw [map_one, one_mul]
      have hcy : gCounit y0 = 0 := by simp [gCounit, y0]
      rw [hx1, hx2, hy1, hy2, hcy, map_zero, cocycle_neg_left]; ring
  right_antipode := by
    apply MvPolynomial.algHom_ext
    intro i
    let f := (mulAlgHomZ A0).comp (Algebra.TensorProduct.map (AlgHom.id ℤ A0) gAntipode)
    fin_cases i
    · change f (gComul x0) = algebraMap ℤ A0 (gCounit x0)
      have : gComul x0 = x0 ⊗ₜ[ℤ] 1 + 1 ⊗ₜ[ℤ] x0 := by simp [gComul, x0]
      have ha : gAntipode x0 = -x0 := by simp [gAntipode, x0]
      have hc : gCounit x0 = 0 := by simp [gCounit, x0]
      rw [this, hc, map_zero, map_add]
      change x0 * gAntipode 1 + 1 * gAntipode x0 = 0
      rw [ha, map_one]; ring
    · change f (gComul y0) = algebraMap ℤ A0 (gCounit y0)
      have : gComul y0 = y0 ⊗ₜ[ℤ] 1 + 1 ⊗ₜ[ℤ] y0 + cocycle (x0 ⊗ₜ[ℤ] 1) (1 ⊗ₜ[ℤ] x0) := by
        simp [gComul, y0]
      rw [this, map_add, map_add, map_cocycle_alg f]
      have hx1 : f (x0 ⊗ₜ[ℤ] 1) = x0 := by change x0 * gAntipode 1 = x0; rw [map_one, mul_one]
      have hx2 : f (1 ⊗ₜ[ℤ] x0) = -x0 := by change 1 * gAntipode x0 = -x0; simp [gAntipode, x0]
      have hy1 : f (y0 ⊗ₜ[ℤ] 1) = y0 := by change y0 * gAntipode 1 = y0; rw [map_one, mul_one]
      have hy2 : f (1 ⊗ₜ[ℤ] y0) = -y0 + x0 ^ 2 - x0 ^ 4 := by
        change 1 * gAntipode y0 = _; simp [gAntipode, y0]
      have hcy : gCounit y0 = 0 := by simp [gCounit, y0]
      rw [hx1, hx2, hy1, hy2, hcy, map_zero, cocycle_neg_right]; ring

/-! ### Section 2: Smoothness, dimension `2`, and unipotence of `G₀` over every field -/

abbrev PK (K : Type*) [CommRing K] : Type _ := MvPolynomial (Fin 2) K

noncomputable def baseEquiv (K : Type*) [Field K] : (K ⊗[ℤ] A0) ≃ₐ[K] PK K :=
  AlgEquiv.ofAlgHom
    (Algebra.TensorProduct.lift (Algebra.ofId K (PK K))
      (MvPolynomial.aeval (R := ℤ) (S₁ := PK K) X) fun _ _ => Commute.all _ _)
    (MvPolynomial.aeval (R := K) (S₁ := K ⊗[ℤ] A0) fun i => (1 : K) ⊗ₜ[ℤ] (X i : A0))
    (MvPolynomial.algHom_ext fun i => by simp)
    (Algebra.TensorProduct.ext (AlgHom.ext fun _ => by simp) (MvPolynomial.algHom_ext fun i => by simp))

noncomputable def deltaK (K : Type*) [Field K] : PK K →ₐ[K] PK K ⊗[K] PK K :=
  aeval ![(X 0 : PK K) ⊗ₜ[K] 1 + 1 ⊗ₜ[K] (X 0 : PK K),
    (X 1 : PK K) ⊗ₜ[K] 1 + 1 ⊗ₜ[K] (X 1 : PK K) +
      cocycle ((X 0 : PK K) ⊗ₜ[K] (1 : PK K)) ((1 : PK K) ⊗ₜ[K] (X 0 : PK K))]

noncomputable def epsK (K : Type*) [Field K] : PK K →ₐ[K] K :=
  aeval ![0, 0]

lemma baseComul_conj (K : Type*) [Field K] (p : PK K) :
    Algebra.TensorProduct.map (baseEquiv K).toAlgHom (baseEquiv K).toAlgHom
        (G0.baseComul K ((baseEquiv K).symm p)) = deltaK K p := by
  let F := (Algebra.TensorProduct.map (baseEquiv K).toAlgHom (baseEquiv K).toAlgHom).comp
    ((G0.baseComul K).comp (baseEquiv K).symm.toAlgHom)
  have h : F = deltaK K := by
    apply MvPolynomial.algHom_ext
    intro i
    let F0 := (Algebra.TensorProduct.map (baseEquiv K).toAlgHom (baseEquiv K).toAlgHom).comp
      (G0.baseComul K)
    let evZ : A0 →ₐ[ℤ] PK K := MvPolynomial.aeval (R := ℤ) (S₁ := PK K) X
    let pL : A0 →ₐ[ℤ] PK K ⊗[K] PK K :=
      ((Algebra.TensorProduct.includeLeft :
        PK K →ₐ[K] PK K ⊗[K] PK K).restrictScalars ℤ).comp evZ
    let pR : A0 →ₐ[ℤ] PK K ⊗[K] PK K :=
      ((Algebra.TensorProduct.includeRight :
        PK K →ₐ[K] PK K ⊗[K] PK K).restrictScalars ℤ).comp evZ
    let Gmap : A0 ⊗[ℤ] A0 →ₐ[ℤ] PK K ⊗[K] PK K :=
      Algebra.TensorProduct.lift pL pR fun b c => Commute.all (pL b) (pR c)
    have hbc : ∀ a : A0, F0 ((1 : K) ⊗ₜ[ℤ] a) = Gmap (gComul a) := by
      intro a
      let inc : A0 →ₐ[ℤ] K ⊗[ℤ] A0 := Algebra.TensorProduct.includeRight
      let toL : A0 →ₐ[ℤ] (K ⊗[ℤ] A0) ⊗[K] (K ⊗[ℤ] A0) :=
        ((Algebra.TensorProduct.includeLeft :
          K ⊗[ℤ] A0 →ₐ[K] (K ⊗[ℤ] A0) ⊗[K] (K ⊗[ℤ] A0)).restrictScalars ℤ).comp inc
      let toR : A0 →ₐ[ℤ] (K ⊗[ℤ] A0) ⊗[K] (K ⊗[ℤ] A0) :=
        ((Algebra.TensorProduct.includeRight :
          K ⊗[ℤ] A0 →ₐ[K] (K ⊗[ℤ] A0) ⊗[K] (K ⊗[ℤ] A0)).restrictScalars ℤ).comp inc
      let Hmap : A0 ⊗[ℤ] A0 →ₐ[ℤ] (K ⊗[ℤ] A0) ⊗[K] (K ⊗[ℤ] A0) :=
        Algebra.TensorProduct.lift toL toR fun b c => Commute.all (toL b) (toR c)
      change (Algebra.TensorProduct.map (baseEquiv K).toAlgHom (baseEquiv K).toAlgHom)
        (1 * Hmap (gComul a)) = Gmap (gComul a)
      rw [one_mul]
      generalize gComul a = z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul b c =>
        simp only [Hmap, Gmap, Algebra.TensorProduct.lift_tmul, toL, toR, inc, pL, pR,
          AlgHom.comp_apply, AlgHom.restrictScalars_apply,
          Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
          map_mul, Algebra.TensorProduct.map_tmul, map_one]
        simp [baseEquiv, evZ]
      | add _ _ ih1 ih2 => simp [ih1, ih2]
    fin_cases i
    · change F0 ((baseEquiv K).symm (X 0)) = deltaK K (X 0)
      have hs : (baseEquiv K).symm (X 0) = (1 : K) ⊗ₜ[ℤ] x0 := by simp [baseEquiv, x0]
      have hgx : gComul x0 = x0 ⊗ₜ[ℤ] 1 + 1 ⊗ₜ[ℤ] x0 := by simp [gComul, x0]
      rw [hs, hbc, hgx, map_add]; simp [Gmap, pL, pR, evZ, deltaK, x0]
    · change F0 ((baseEquiv K).symm (X 1)) = deltaK K (X 1)
      have hs : (baseEquiv K).symm (X 1) = (1 : K) ⊗ₜ[ℤ] y0 := by simp [baseEquiv, y0]
      have hgy : gComul y0 = y0 ⊗ₜ[ℤ] 1 + 1 ⊗ₜ[ℤ] y0 + cocycle (x0 ⊗ₜ[ℤ] 1) (1 ⊗ₜ[ℤ] x0) := by
        simp [gComul, y0]
      have hGc : Gmap (cocycle (x0 ⊗ₜ[ℤ] 1) (1 ⊗ₜ[ℤ] x0)) =
        cocycle (Gmap (x0 ⊗ₜ[ℤ] 1)) (Gmap (1 ⊗ₜ[ℤ] x0)) := by simp only [cocycle, map_sub, map_mul, map_pow, map_ofNat]
      rw [hs, hbc, hgy, map_add, map_add, hGc]
      simp [Gmap, pL, pR, evZ, deltaK, x0, y0]
  exact AlgHom.congr_fun h p

lemma baseCounit_conj (K : Type*) [Field K] (p : PK K) :
    G0.baseCounit K ((baseEquiv K).symm p) = epsK K p := by
  have h : (G0.baseCounit K).comp (baseEquiv K).symm.toAlgHom = epsK K := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · have hs : (baseEquiv K).symm (X 0) = (1 : K) ⊗ₜ[ℤ] x0 := by simp [baseEquiv, x0]
      have hc : gCounit x0 = 0 := by simp [gCounit, x0]
      change G0.baseCounit K ((baseEquiv K).symm (X 0)) = epsK K (X 0)
      rw [hs]; change (1 : K) * algebraMap ℤ K (gCounit x0) = _
      rw [hc, map_zero, mul_zero]; simp [epsK]
    · have hs : (baseEquiv K).symm (X 1) = (1 : K) ⊗ₜ[ℤ] y0 := by simp [baseEquiv, y0]
      have hc : gCounit y0 = 0 := by simp [gCounit, y0]
      change G0.baseCounit K ((baseEquiv K).symm (X 1)) = epsK K (X 1)
      rw [hs]; change (1 : K) * algebraMap ℤ K (gCounit y0) = _
      rw [hc, map_zero, mul_zero]; simp [epsK]
  exact AlgHom.congr_fun h p

def wdeg (s : Fin 2 →₀ ℕ) : ℕ := s 0 + 4 * s 1

lemma wdeg_zero : wdeg 0 = 0 := rfl

lemma wdeg_add (s t : Fin 2 →₀ ℕ) : wdeg (s + t) = wdeg s + wdeg t := by
  simp only [wdeg, Finsupp.add_apply]; omega

noncomputable def filtSub (K : Type*) [Field K] (d : ℕ) : Submodule K (PK K ⊗[K] PK K) :=
  Submodule.span K
    {z | ∃ (u : PK K) (t : Fin 2 →₀ ℕ), wdeg t < d ∧ z = u ⊗ₜ[K] monomial t (1 : K)}

lemma mem_filtSub_gen {K : Type*} [Field K] {d : ℕ} (u : PK K) (t : Fin 2 →₀ ℕ) (ht : wdeg t < d) :
    u ⊗ₜ[K] monomial t (1 : K) ∈ filtSub K d :=
  Submodule.subset_span ⟨u, t, ht, rfl⟩

lemma filtSub_mul_filtSub {K : Type*} [Field K] {d₁ d₂ : ℕ} {z₁ z₂ : PK K ⊗[K] PK K}
    (h₁ : z₁ ∈ filtSub K d₁) (h₂ : z₂ ∈ filtSub K d₂) :
    z₁ * z₂ ∈ filtSub K (d₁ + d₂) := by
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ ha hb => by rw [add_mul]; exact add_mem ha hb)
    (fun c _ _ ha => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha) h₁
  rintro _ ⟨u₁, t₁, ht₁, rfl⟩
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ ha hb => by rw [mul_add]; exact add_mem ha hb)
    (fun c _ _ ha => by rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha) h₂
  rintro _ ⟨u₂, t₂, ht₂, rfl⟩
  rw [Algebra.TensorProduct.tmul_mul_tmul, monomial_mul, one_mul]
  exact mem_filtSub_gen (u₁ * u₂) (t₁ + t₂) (by rw [wdeg_add]; omega)

lemma filtSub_mul_right {K : Type*} [Field K] {d : ℕ} {z : PK K ⊗[K] PK K}
    (hz : z ∈ filtSub K d) (t₂ : Fin 2 →₀ ℕ) :
    z * ((1 : PK K) ⊗ₜ[K] monomial t₂ (1 : K)) ∈ filtSub K (d + wdeg t₂) := by
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ ha hb => by rw [add_mul]; exact add_mem ha hb)
    (fun c _ _ ha => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha) hz
  rintro _ ⟨u₁, t₁, ht₁, rfl⟩
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, monomial_mul, one_mul]
  exact mem_filtSub_gen u₁ (t₁ + t₂) (by rw [wdeg_add]; omega)

lemma filtSub_mul_left {K : Type*} [Field K] {d : ℕ} (t₁ : Fin 2 →₀ ℕ) {z : PK K ⊗[K] PK K}
    (hz : z ∈ filtSub K d) :
    ((1 : PK K) ⊗ₜ[K] monomial t₁ (1 : K)) * z ∈ filtSub K (wdeg t₁ + d) := by
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ ha hb => by rw [mul_add]; exact add_mem ha hb)
    (fun c _ _ ha => by rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha) hz
  rintro _ ⟨u₂, t₂, ht₂, rfl⟩
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, monomial_mul, one_mul]
  exact mem_filtSub_gen u₂ (t₁ + t₂) (by rw [wdeg_add]; omega)

lemma deltaK_sub_mem_filtSub {K : Type*} [Field K] (s : Fin 2 →₀ ℕ) :
    deltaK K (monomial s (1 : K)) - (1 : PK K) ⊗ₜ[K] monomial s (1 : K) ∈ filtSub K (wdeg s) := by
  have hmul : ∀ s₁ s₂ : Fin 2 →₀ ℕ,
      deltaK K (monomial s₁ 1) - 1 ⊗ₜ[K] monomial s₁ 1 ∈ filtSub K (wdeg s₁) →
      deltaK K (monomial s₂ 1) - 1 ⊗ₜ[K] monomial s₂ 1 ∈ filtSub K (wdeg s₂) →
      deltaK K (monomial (s₁ + s₂) 1) - 1 ⊗ₜ[K] monomial (s₁ + s₂) 1 ∈
        filtSub K (wdeg (s₁ + s₂)) := by
    intro s₁ s₂ h₁ h₂
    set a := deltaK K (monomial s₁ 1) - 1 ⊗ₜ[K] monomial s₁ 1
    set b := deltaK K (monomial s₂ 1) - 1 ⊗ₜ[K] monomial s₂ 1
    have hmon : monomial (s₁ + s₂) (1 : K) = monomial s₁ 1 * monomial s₂ 1 := by
      rw [monomial_mul, one_mul]
    have hid : deltaK K (monomial (s₁ + s₂) 1) - 1 ⊗ₜ[K] monomial (s₁ + s₂) 1 =
        a * b + a * (1 ⊗ₜ[K] monomial s₂ 1) + (1 ⊗ₜ[K] monomial s₁ 1) * b := by
      rw [hmon, map_mul]
      have ha : deltaK K (monomial s₁ 1) = a + 1 ⊗ₜ[K] monomial s₁ 1 := by simp [a]
      have hb : deltaK K (monomial s₂ 1) = b + 1 ⊗ₜ[K] monomial s₂ 1 := by simp [b]
      have ht : (1 : PK K) ⊗ₜ[K] (monomial s₁ (1 : K) * monomial s₂ (1 : K)) =
          ((1 : PK K) ⊗ₜ[K] monomial s₁ 1) * ((1 : PK K) ⊗ₜ[K] monomial s₂ 1) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rw [ha, hb, ht]
      ring
    rw [hid, wdeg_add]
    exact add_mem (add_mem (filtSub_mul_filtSub h₁ h₂) (filtSub_mul_right h₁ s₂))
      (filtSub_mul_left s₁ h₂)
  have hsingle : ∀ i : Fin 2,
      deltaK K (monomial (Finsupp.single i 1) 1) -
        1 ⊗ₜ[K] monomial (Finsupp.single i 1) 1 ∈ filtSub K (wdeg (Finsupp.single i 1)) := by
    intro i
    fin_cases i
    · change deltaK K (X 0) - 1 ⊗ₜ[K] (X 0 : PK K) ∈ filtSub K (wdeg (Finsupp.single 0 1))
      have hw : wdeg (Finsupp.single (0 : Fin 2) 1) = 1 := by simp [wdeg]
      rw [hw]
      have hd0 : deltaK K (X 0) = (X 0 : PK K) ⊗ₜ[K] 1 + 1 ⊗ₜ[K] (X 0 : PK K) := by
        simp [deltaK]
      rw [hd0, add_sub_cancel_right]
      have h1m : (1 : PK K) = monomial 0 1 := rfl
      rw [h1m]; exact mem_filtSub_gen (X 0) 0 (by simp [wdeg])
    · change deltaK K (X 1) - 1 ⊗ₜ[K] (X 1 : PK K) ∈ filtSub K (wdeg (Finsupp.single 1 1))
      have hw : wdeg (Finsupp.single (1 : Fin 2) 1) = 4 := by simp [wdeg]
      rw [hw]
      have hd1 : deltaK K (X 1) = (X 1 : PK K) ⊗ₜ[K] 1 + 1 ⊗ₜ[K] (X 1 : PK K) +
          cocycle ((X 0 : PK K) ⊗ₜ[K] 1) (1 ⊗ₜ[K] (X 0 : PK K)) := by simp [deltaK]
      rw [hd1]
      have heq : (X 1 : PK K) ⊗ₜ[K] (1 : PK K) + (1 : PK K) ⊗ₜ[K] (X 1 : PK K) +
          cocycle ((X 0 : PK K) ⊗ₜ[K] (1 : PK K)) ((1 : PK K) ⊗ₜ[K] (X 0 : PK K)) -
          (1 : PK K) ⊗ₜ[K] (X 1 : PK K) =
          (X 1 : PK K) ⊗ₜ[K] monomial 0 (1 : K) +
          (X 0 : PK K) ⊗ₜ[K] monomial (Finsupp.single 0 1) (1 : K) +
          (-(2 : PK K) * (X 0) ^ 3) ⊗ₜ[K] monomial (Finsupp.single 0 1) (1 : K) +
          (-(3 : PK K) * (X 0) ^ 2) ⊗ₜ[K] monomial (Finsupp.single 0 2) (1 : K) +
          (-(2 : PK K) * X 0) ⊗ₜ[K] monomial (Finsupp.single 0 3) (1 : K) := by
        have hx1 : (X 0 : PK K) = monomial (Finsupp.single 0 1) 1 := rfl
        have hx2 : (X 0 : PK K) ^ 2 = monomial (Finsupp.single 0 2) 1 := by
          rw [sq, hx1, monomial_mul, one_mul, ← Finsupp.single_add]
        have hx3 : (X 0 : PK K) ^ 3 = monomial (Finsupp.single 0 3) 1 := by
          rw [pow_succ, hx2, hx1, monomial_mul, one_mul, ← Finsupp.single_add]
        unfold cocycle
        simp only [Algebra.TensorProduct.tmul_pow, one_pow, Algebra.TensorProduct.tmul_mul_tmul,
          mul_one, one_mul]
        have hc1 : (1 : PK K ⊗[K] PK K) = (1 : PK K) ⊗ₜ[K] (1 : PK K) := rfl
        have hc2 : (2 : PK K ⊗[K] PK K) = (2 : PK K) ⊗ₜ[K] (1 : PK K) := by
          calc (2 : PK K ⊗[K] PK K) = 1 + 1 := by norm_num
            _ = (1 + 1 : PK K) ⊗ₜ[K] 1 := by rw [TensorProduct.add_tmul]; rfl
            _ = (2 : PK K) ⊗ₜ[K] 1 := by norm_num
        have hc3 : (3 : PK K ⊗[K] PK K) = (3 : PK K) ⊗ₜ[K] (1 : PK K) := by
          calc (3 : PK K ⊗[K] PK K) = 2 + 1 := by norm_num
            _ = (2 + 1 : PK K) ⊗ₜ[K] 1 := by rw [TensorProduct.add_tmul, ← hc2, ← hc1]
            _ = (3 : PK K) ⊗ₜ[K] 1 := by norm_num
        rw [hc2, hc3]
        simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, neg_mul,
          TensorProduct.neg_tmul, show monomial (0 : Fin 2 →₀ ℕ) (1 : K) = 1 from rfl]
        rw [← hx3, ← hx2, ← hx1]
        abel
      rw [heq]
      refine add_mem (add_mem (add_mem (add_mem ?_ ?_) ?_) ?_) ?_
      · exact mem_filtSub_gen _ 0 (by simp [wdeg])
      · exact mem_filtSub_gen _ (Finsupp.single 0 1) (by simp [wdeg])
      · exact mem_filtSub_gen _ (Finsupp.single 0 1) (by simp [wdeg])
      · exact mem_filtSub_gen _ (Finsupp.single 0 2) (by simp [wdeg])
      · exact mem_filtSub_gen _ (Finsupp.single 0 3) (by simp [wdeg])
  have hpow : ∀ (i : Fin 2) (m : ℕ),
      deltaK K (monomial (Finsupp.single i m) 1) -
        1 ⊗ₜ[K] monomial (Finsupp.single i m) 1 ∈ filtSub K (wdeg (Finsupp.single i m)) := by
    intro i m
    induction m with
    | zero =>
      rw [Finsupp.single_zero]
      change deltaK K 1 - 1 ⊗ₜ[K] 1 ∈ _
      rw [map_one]; change (1 : PK K) ⊗ₜ[K] 1 - 1 ⊗ₜ[K] 1 ∈ _; rw [sub_self]; exact zero_mem _
    | succ m ih =>
      rw [Finsupp.single_add]
      exact hmul _ _ ih (hsingle i)
  refine Finsupp.induction s ?_ ?_
  · change deltaK K 1 - 1 ⊗ₜ[K] 1 ∈ _
    rw [map_one]; change (1 : PK K) ⊗ₜ[K] 1 - 1 ⊗ₜ[K] 1 ∈ _; rw [sub_self]; exact zero_mem _
  · intro i m t _ _ iht
    exact hmul _ _ (hpow i m) iht

lemma filtSub_proj_eq_zero {K : Type*} [Field K] {d : ℕ} {z : PK K ⊗[K] PK K}
    (hz : z ∈ filtSub K d) {s : Fin 2 →₀ ℕ} (hs : d ≤ wdeg s) :
    TensorProduct.rid K (PK K) (TensorProduct.map LinearMap.id (lcoeff K s) z) = 0 := by
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ ha hb => by simp [ha, hb])
    (fun c _ _ ha => by simp [ha]) hz
  rintro _ ⟨u, t, ht, rfl⟩
  have hne : t ≠ s := fun h => by subst h; omega
  simp [lcoeff_apply, coeff_monomial, hne]

lemma deltaK_proj {K : Type*} [Field K] {s s₀ : Fin 2 →₀ ℕ} (hs : wdeg s ≤ wdeg s₀) :
    TensorProduct.rid K (PK K)
        (TensorProduct.map LinearMap.id (lcoeff K s₀) (deltaK K (monomial s 1))) =
      if s = s₀ then 1 else 0 := by
  have hsub := filtSub_proj_eq_zero (deltaK_sub_mem_filtSub (K := K) s) hs
  rw [map_sub, map_sub, sub_eq_zero] at hsub
  rw [hsub]
  simp only [TensorProduct.map_tmul, LinearMap.id_apply, lcoeff_apply, coeff_monomial,
    TensorProduct.rid_tmul]
  split_ifs <;> simp

noncomputable def vcoeff {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (s : Fin 2 →₀ ℕ) : V ⊗[K] PK K →ₗ[K] V :=
  (TensorProduct.rid K V).toLinearMap.comp (TensorProduct.map LinearMap.id (lcoeff K s))

lemma tensor_mvPoly_decomp {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (z : V ⊗[K] PK K) :
    ∃ S : Finset (Fin 2 →₀ ℕ), z = ∑ s ∈ S, vcoeff s z ⊗ₜ[K] monomial s (1 : K) := by
  refine TensorProduct.induction_on z ⟨∅, by simp⟩ ?_ ?_
  · intro v p
    refine ⟨p.support, ?_⟩
    conv_lhs => rw [p.as_sum]
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hvc : vcoeff s (v ⊗ₜ[K] p) = coeff s p • v := by simp [vcoeff, lcoeff_apply]
    have hsm : monomial s (coeff s p) = coeff s p • monomial s (1 : K) := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [hvc, hsm, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  · rintro z₁ z₂ ⟨S₁, h₁⟩ ⟨S₂, h₂⟩
    classical
    refine ⟨S₁ ∪ S₂, ?_⟩
    have hv : ∀ (w : V ⊗[K] PK K) (S : Finset (Fin 2 →₀ ℕ)),
        w = ∑ s ∈ S, vcoeff s w ⊗ₜ[K] monomial s (1 : K) →
        ∀ t ∉ S, vcoeff t w = 0 := by
      intro w S hw t ht
      conv_lhs => rw [hw]
      rw [map_sum]
      refine Finset.sum_eq_zero fun s hs => ?_
      have hne : s ≠ t := fun h => ht (h ▸ hs)
      simp [vcoeff, lcoeff_apply, coeff_monomial, hne]
    have e₁ : z₁ = ∑ s ∈ S₁ ∪ S₂, vcoeff s z₁ ⊗ₜ[K] monomial s (1 : K) := by
      conv_lhs => rw [h₁]
      refine Finset.sum_subset Finset.subset_union_left fun s _ hs => ?_
      rw [hv z₁ S₁ h₁ s hs, TensorProduct.zero_tmul]
    have e₂ : z₂ = ∑ s ∈ S₁ ∪ S₂, vcoeff s z₂ ⊗ₜ[K] monomial s (1 : K) := by
      conv_lhs => rw [h₂]
      refine Finset.sum_subset Finset.subset_union_right fun s _ hs => ?_
      rw [hv z₂ S₂ h₂ s hs, TensorProduct.zero_tmul]
    conv_lhs => rw [e₁, e₂]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_add, TensorProduct.add_tmul]

lemma epsK_eq_lcoeff_zero (K : Type*) [Field K] : (epsK K).toLinearMap = lcoeff K 0 := by
  refine LinearMap.ext fun p => ?_
  rw [p.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  change epsK K (monomial s (coeff s p)) = coeff 0 (monomial s (coeff s p))
  rw [epsK, aeval_monomial, coeff_monomial]
  by_cases hs : s = 0
  · subst hs; simp
  · rw [if_neg hs]
    have hex : ∃ i : Fin 2, s i ≠ 0 := by
      by_contra h; push Not at h; exact hs (Finsupp.ext h)
    rcases hex with ⟨i, hi⟩
    have hp0 : (s.prod fun j e => (![(0 : K), 0] j) ^ e) = 0 := by
      rw [Finsupp.prod]
      refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hi) ?_
      fin_cases i
      · exact zero_pow hi
      · exact zero_pow hi
    simp [hp0]

theorem G0_isSmoothUnipotent : G0.IsSmoothUnipotent 2 := by
  refine ⟨⟨Algebra.instFormallySmoothMvPolynomial (Fin 2), Algebra.FinitePresentation.mvPolynomial ℤ ℤ (Fin 2)⟩, fun K _ => ?_⟩
  refine ⟨(baseEquiv K).toMulEquiv.isDomain (PK K), ?_, ?_⟩
  · rw [ringKrullDim_eq_of_ringEquiv (baseEquiv K).toRingEquiv,
      MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
    simp
  · intro V _ _ _ ρ ⟨hcounit, hcoassoc⟩
    let e := (baseEquiv K).toLinearEquiv
    let ρ' : V →ₗ[K] V ⊗[K] PK K := (TensorProduct.map LinearMap.id e.toLinearMap).comp ρ
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
    obtain ⟨S, hS⟩ := tensor_mvPoly_decomp (ρ' v₀)
    classical
    let S' : Finset (Fin 2 →₀ ℕ) := S.filter fun s => vcoeff s (ρ' v₀) ≠ 0
    have hS' : ρ' v₀ = ∑ s ∈ S', vcoeff s (ρ' v₀) ⊗ₜ[K] monomial s (1 : K) := by
      conv_lhs => rw [hS]
      refine (Finset.sum_subset (Finset.filter_subset _ S) fun s hs hnot => ?_).symm
      have hz : vcoeff s (ρ' v₀) = 0 := by
        by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hs, hne⟩)
      rw [hz, TensorProduct.zero_tmul]
    have hv0_coeff : vcoeff 0 (ρ' v₀) = v₀ := by
      have heps : (epsK K).toLinearMap.comp e.toLinearMap = (G0.baseCounit K).toLinearMap :=
        LinearMap.ext fun x => by simpa [e] using (baseCounit_conj K (baseEquiv K x)).symm
      calc vcoeff 0 (ρ' v₀)
          = TensorProduct.rid K V
              (TensorProduct.map LinearMap.id (epsK K).toLinearMap (ρ' v₀)) := by
            unfold vcoeff; rw [← epsK_eq_lcoeff_zero]; rfl
        _ = TensorProduct.rid K V
              (TensorProduct.map LinearMap.id (G0.baseCounit K).toLinearMap (ρ v₀)) := by
            change TensorProduct.rid K V (((TensorProduct.map LinearMap.id (epsK K).toLinearMap).comp (TensorProduct.map LinearMap.id e.toLinearMap)) (ρ v₀)) = _
            rw [← TensorProduct.map_comp, LinearMap.id_comp, heps]
        _ = v₀ := hcounit v₀
    have hne : S'.Nonempty := by
      refine ⟨0, Finset.mem_filter.mpr ⟨?_, by rw [hv0_coeff]; exact hv₀⟩⟩
      by_contra h0
      have : vcoeff 0 (ρ' v₀) = 0 := by
        conv_lhs => rw [hS]
        rw [map_sum]
        refine Finset.sum_eq_zero fun s hs => ?_
        have hne0 : s ≠ 0 := fun h => h0 (h ▸ hs)
        simp [vcoeff, lcoeff_apply, coeff_monomial, hne0]
      exact hv₀ (hv0_coeff ▸ this)
    obtain ⟨s₀, hs₀, hmax⟩ := S'.exists_max_image wdeg hne
    have hw_ne : vcoeff s₀ (ρ' v₀) ≠ 0 := (Finset.mem_filter.mp hs₀).2
    have hco' :
        TensorProduct.assoc K V (PK K) (PK K) (TensorProduct.map ρ' LinearMap.id (ρ' v₀)) =
          TensorProduct.map LinearMap.id (deltaK K).toLinearMap (ρ' v₀) := by
      have hdel : (deltaK K).toLinearMap.comp e.toLinearMap =
          (TensorProduct.map e.toLinearMap e.toLinearMap).comp (G0.baseComul K).toLinearMap :=
        LinearMap.ext fun x => by
          have h := (baseComul_conj K (baseEquiv K x)).symm
          rw [AlgEquiv.symm_apply_apply] at h
          exact h
      have := congrArg
        (TensorProduct.map LinearMap.id (TensorProduct.map e.toLinearMap e.toLinearMap))
        (hcoassoc v₀)
      have hlhs :
          TensorProduct.map LinearMap.id (TensorProduct.map e.toLinearMap e.toLinearMap)
              (TensorProduct.assoc K V (K ⊗[ℤ] A0) (K ⊗[ℤ] A0)
                (TensorProduct.map ρ LinearMap.id (ρ v₀))) =
            TensorProduct.assoc K V (PK K) (PK K)
              (TensorProduct.map ρ' LinearMap.id (ρ' v₀)) := by
        have hfun :
            (TensorProduct.map (LinearMap.id (R := K) (M := V))
                (TensorProduct.map e.toLinearMap e.toLinearMap)).comp
              ((TensorProduct.assoc K V (K ⊗[ℤ] A0) (K ⊗[ℤ] A0)).toLinearMap.comp
                (TensorProduct.map ρ LinearMap.id)) =
            (TensorProduct.assoc K V (PK K) (PK K)).toLinearMap.comp
              ((TensorProduct.map ρ' LinearMap.id).comp
                (TensorProduct.map LinearMap.id e.toLinearMap)) := by
          refine TensorProduct.ext' fun v a => ?_
          change TensorProduct.map LinearMap.id (TensorProduct.map e.toLinearMap e.toLinearMap)
              (TensorProduct.assoc K V (K ⊗[ℤ] A0) (K ⊗[ℤ] A0) (ρ v ⊗ₜ[K] a)) =
            TensorProduct.assoc K V (PK K) (PK K) (ρ' v ⊗ₜ[K] e a)
          change _ = TensorProduct.assoc K V (PK K) (PK K)
            (TensorProduct.map LinearMap.id e.toLinearMap (ρ v) ⊗ₜ[K] e a)
          generalize ρ v = u
          induction u using TensorProduct.induction_on with
          | zero => simp only [TensorProduct.zero_tmul, map_zero]
          | tmul w b => rfl
          | add _ _ ih1 ih2 => simp only [TensorProduct.add_tmul, map_add, ih1, ih2]
        exact congrArg (fun f : V ⊗[K] (K ⊗[ℤ] A0) →ₗ[K] V ⊗[K] (PK K ⊗[K] PK K) => f (ρ v₀)) hfun
      rw [hlhs] at this
      rw [this]
      change _ = ((TensorProduct.map LinearMap.id (deltaK K).toLinearMap).comp (TensorProduct.map LinearMap.id e.toLinearMap)) (ρ v₀)
      rw [← TensorProduct.map_comp, LinearMap.id_comp, hdel]
      have hcomp :
          TensorProduct.map (LinearMap.id (R := K) (M := V))
              ((TensorProduct.map e.toLinearMap e.toLinearMap).comp
                (G0.baseComul K).toLinearMap) =
            (TensorProduct.map (LinearMap.id (R := K) (M := V))
              (TensorProduct.map e.toLinearMap e.toLinearMap)).comp
              (TensorProduct.map (LinearMap.id (R := K) (M := V))
                (G0.baseComul K).toLinearMap) :=
        TensorProduct.ext' fun _ _ => rfl
      exact (congrArg (fun g => g (ρ v₀)) hcomp).symm
    let proj : V ⊗[K] (PK K ⊗[K] PK K) →ₗ[K] V ⊗[K] PK K :=
      (TensorProduct.rid K (V ⊗[K] PK K)).toLinearMap.comp
        ((TensorProduct.map LinearMap.id (lcoeff K s₀)).comp
          (TensorProduct.assoc K V (PK K) (PK K)).symm.toLinearMap)
    have hproj := congrArg proj hco'
    have hlhs :
        proj (TensorProduct.assoc K V (PK K) (PK K)
            (TensorProduct.map ρ' LinearMap.id (ρ' v₀))) =
          ρ' (vcoeff s₀ (ρ' v₀)) := by
      conv_lhs => rw [hS']
      rw [map_sum, map_sum, map_sum]
      rw [Finset.sum_eq_single s₀]
      · simp [proj, lcoeff_apply, coeff_monomial]
      · intro s _ hne'; simp [proj, lcoeff_apply, coeff_monomial, hne']
      · intro h; exact absurd hs₀ h
    have hproj_tmul : ∀ (v : V) (q : PK K ⊗[K] PK K),
        proj (v ⊗ₜ[K] q) =
          v ⊗ₜ[K] TensorProduct.rid K (PK K) (TensorProduct.map LinearMap.id (lcoeff K s₀) q) := by
      intro v q
      induction q using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [proj, TensorProduct.tmul_smul]
      | add _ _ ih1 ih2 => simp [TensorProduct.tmul_add, ih1, ih2]
    have hrhs :
        proj (TensorProduct.map LinearMap.id (deltaK K).toLinearMap (ρ' v₀)) =
          vcoeff s₀ (ρ' v₀) ⊗ₜ[K] (1 : PK K) := by
      conv_lhs => rw [hS']
      simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply, AlgHom.toLinearMap_apply,
        hproj_tmul]
      rw [Finset.sum_eq_single s₀]
      · rw [deltaK_proj le_rfl, if_pos rfl]
      · intro s hs hne'
        rw [deltaK_proj (hmax s hs), if_neg hne', TensorProduct.tmul_zero]
      · intro h; exact absurd hs₀ h
    rw [hlhs, hrhs] at hproj
    refine ⟨vcoeff s₀ (ρ' v₀), hw_ne, ?_⟩
    have hinj := congrArg (TensorProduct.map (LinearMap.id (R := K) (M := V)) e.symm.toLinearMap)
      hproj
    have hid_map :
        TensorProduct.map (LinearMap.id (R := K) (M := V)) e.symm.toLinearMap
          (ρ' (vcoeff s₀ (ρ' v₀))) = ρ (vcoeff s₀ (ρ' v₀)) := by
      change ((TensorProduct.map LinearMap.id e.symm.toLinearMap).comp
        (TensorProduct.map LinearMap.id e.toLinearMap)) _ = _
      rw [← TensorProduct.map_comp, LinearMap.id_comp]
      have heid : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id :=
        LinearMap.ext fun x => e.symm_apply_apply x
      rw [heid, TensorProduct.map_id, LinearMap.id_apply]
    rw [hid_map, TensorProduct.map_tmul, LinearMap.id_apply] at hinj
    have he1 : e.symm.toLinearMap (1 : PK K) = (1 : K ⊗[ℤ] A0) := map_one (baseEquiv K).symm
    rwa [he1] at hinj

/-! ### Section 3: `G₀(𝔽₂) ≅ C₂ × C₂` has infinite (in fact tame) representation type over `𝔽₂` -/

lemma cocycle_zmod2 (a b : ZMod 2) : cocycle a b = 0 := by
  fin_cases a <;> fin_cases b <;> decide

lemma pointOne_x0 : G0.pointOne (ZMod 2) x0 = 0 := by
  change (Int.castRingHom (ZMod 2)) (gCounit x0) = 0
  have : gCounit x0 = 0 := by simp [gCounit, x0]
  simp [this]

lemma pointOne_y0 : G0.pointOne (ZMod 2) y0 = 0 := by
  change (Int.castRingHom (ZMod 2)) (gCounit y0) = 0
  have : gCounit y0 = 0 := by simp [gCounit, y0]
  simp [this]

lemma pointMul_x0 (g h : A0 →+* ZMod 2) : G0.pointMul g h x0 = g x0 + h x0 := by
  have hgx : gComul x0 = x0 ⊗ₜ[ℤ] 1 + 1 ⊗ₜ[ℤ] x0 := by simp [gComul, x0]
  change (Algebra.TensorProduct.lift (AlgHom.ofLinearMap g.toIntLinearMap g.map_one g.map_mul)
    (AlgHom.ofLinearMap h.toIntLinearMap h.map_one h.map_mul) fun _ _ => Commute.all _ _)
    (gComul x0) = _
  rw [hgx, map_add]; simp

lemma pointMul_y0 (g h : A0 →+* ZMod 2) : G0.pointMul g h y0 = g y0 + h y0 := by
  have hgy : gComul y0 = y0 ⊗ₜ[ℤ] 1 + 1 ⊗ₜ[ℤ] y0 + cocycle (x0 ⊗ₜ[ℤ] 1) (1 ⊗ₜ[ℤ] x0) := by
    simp [gComul, y0]
  change (Algebra.TensorProduct.lift (AlgHom.ofLinearMap g.toIntLinearMap g.map_one g.map_mul)
    (AlgHom.ofLinearMap h.toIntLinearMap h.map_one h.map_mul) fun _ _ => Commute.all _ _) (gComul y0) = _
  rw [hgy, map_add, map_add, map_cocycle_alg]
  simp [cocycle_zmod2]

noncomputable def mkPoint2 (a b : ZMod 2) : A0 →+* ZMod 2 :=
  (MvPolynomial.aeval (R := ℤ) (S₁ := ZMod 2) ![a, b]).toRingHom

section HellerReiner

variable (K : Type*) [Field K] [CharP K 2]

def zmodToK (c : ZMod 2) : K :=
  if c = 0 then 0 else 1

lemma zmodToK_add (a b : ZMod 2) : zmodToK K (a + b) = zmodToK K a + zmodToK K b := by
  have h2 : (1 : K) + 1 = 0 := by
    rw [one_add_one_eq_two]; exact_mod_cast CharP.cast_eq_zero K 2
  fin_cases a <;> fin_cases b
  · change zmodToK K 0 = zmodToK K 0 + zmodToK K 0; simp [zmodToK]
  · change zmodToK K 1 = zmodToK K 0 + zmodToK K 1; simp [zmodToK]
  · change zmodToK K 1 = zmodToK K 1 + zmodToK K 0; simp [zmodToK]
  · change zmodToK K 0 = zmodToK K 1 + zmodToK K 1; simp [zmodToK, h2]

def sEnd (n : ℕ) : Module.End K (Fin (2 * n + 1) → K) where
  toFun v k := if hk : n + 1 ≤ k.val then v ⟨k.val - (n + 1), by omega⟩ else 0
  map_add' u v := by ext k; dsimp; split_ifs <;> simp
  map_smul' c v := by ext k; dsimp; split_ifs <;> simp

def tEnd (n : ℕ) : Module.End K (Fin (2 * n + 1) → K) where
  toFun v k := if hk : n + 1 ≤ k.val then v ⟨k.val - n, by omega⟩ else 0
  map_add' u v := by ext k; dsimp; split_ifs <;> simp
  map_smul' c v := by ext k; dsimp; split_ifs <;> simp

omit [CharP K 2] in
lemma sEnd_mul_sEnd (n : ℕ) : sEnd K n * sEnd K n = 0 := by
  refine LinearMap.ext fun v => funext fun k => ?_
  change sEnd K n (sEnd K n v) k = 0
  dsimp [sEnd, tEnd]
  split_ifs with h1 h2
  · omega
  · rfl
  · rfl

omit [CharP K 2] in
lemma tEnd_mul_tEnd (n : ℕ) : tEnd K n * tEnd K n = 0 := by
  refine LinearMap.ext fun v => funext fun k => ?_
  change tEnd K n (tEnd K n v) k = 0
  dsimp [sEnd, tEnd]
  split_ifs with h1 h2
  · omega
  · rfl
  · rfl

omit [CharP K 2] in
lemma sEnd_mul_tEnd (n : ℕ) : sEnd K n * tEnd K n = 0 := by
  refine LinearMap.ext fun v => funext fun k => ?_
  change sEnd K n (tEnd K n v) k = 0
  dsimp [sEnd, tEnd]
  split_ifs with h1 h2
  · omega
  · rfl
  · rfl

omit [CharP K 2] in
lemma tEnd_mul_sEnd (n : ℕ) : tEnd K n * sEnd K n = 0 := by
  refine LinearMap.ext fun v => funext fun k => ?_
  change tEnd K n (sEnd K n v) k = 0
  dsimp [sEnd, tEnd]
  split_ifs with h1 h2
  · omega
  · rfl
  · rfl

omit [CharP K 2] in
lemma sEnd_single_lt {n j : ℕ} (hj : j < n) :
    sEnd K n (Pi.single ⟨j, by omega⟩ 1) = Pi.single ⟨n + 1 + j, by omega⟩ 1 := by
  ext ⟨k, hk⟩
  simp only [sEnd, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, Fin.ext_iff]
  split_ifs with h1 h2 h3
  · rfl
  · omega
  · omega
  · rfl
  · omega
  · rfl

omit [CharP K 2] in
lemma sEnd_single_n (n : ℕ) : sEnd K n (Pi.single ⟨n, by omega⟩ 1) = 0 := by
  ext ⟨k, hk⟩
  simp only [sEnd, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, Fin.ext_iff, Pi.zero_apply]
  split_ifs with h1 h2
  · omega
  · rfl
  · rfl

omit [CharP K 2] in
lemma sEnd_single_hi {n j : ℕ} (hj : j < n) :
    sEnd K n (Pi.single ⟨n + 1 + j, by omega⟩ 1) = 0 := by
  rw [← sEnd_single_lt K hj, ← Module.End.mul_apply, sEnd_mul_sEnd, LinearMap.zero_apply]

omit [CharP K 2] in
lemma tEnd_single_succ {n j : ℕ} (hj : j < n) :
    tEnd K n (Pi.single ⟨j + 1, by omega⟩ 1) = Pi.single ⟨n + 1 + j, by omega⟩ 1 := by
  ext ⟨k, hk⟩
  simp only [tEnd, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, Fin.ext_iff]
  split_ifs with h1 h2 h3
  · rfl
  · omega
  · omega
  · rfl
  · omega
  · rfl

omit [CharP K 2] in
lemma tEnd_single_zero (n : ℕ) : tEnd K n (Pi.single ⟨0, by omega⟩ 1) = 0 := by
  ext ⟨k, hk⟩
  simp only [tEnd, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, Fin.ext_iff, Pi.zero_apply]
  split_ifs with h1 h2
  · omega
  · rfl
  · rfl

noncomputable def stringRep (n : ℕ) (g : A0 →+* ZMod 2) : Module.End K (Fin (2 * n + 1) → K) :=
  1 + zmodToK K (g x0) • sEnd K n + zmodToK K (g y0) • tEnd K n

lemma stringRep_isPointRep (n : ℕ) : IsPointRep G0 (ZMod 2) (stringRep K n) := by
  refine ⟨?_, fun g h => ?_⟩
  · simp [stringRep, pointOne_x0, pointOne_y0, zmodToK]
  · simp only [stringRep, pointMul_x0, pointMul_y0, zmodToK_add, add_smul]
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
      sEnd_mul_sEnd, tEnd_mul_tEnd, sEnd_mul_tEnd, tEnd_mul_sEnd, smul_zero, add_zero]
    abel

omit [CharP K 2] in
lemma idempotent_comm_st_trivial (n : ℕ) (φ : Module.End K (Fin (2 * n + 1) → K))
    (hidem : φ * φ = φ) (hS : φ * sEnd K n = sEnd K n * φ)
    (hT : φ * tEnd K n = tEnd K n * φ) : φ = 0 ∨ φ = 1 := by
  let c : ℕ → ℕ → K := fun i l =>
    if h : i ≤ n ∧ l ≤ n then φ (Pi.single ⟨l, by omega⟩ 1) ⟨i, by omega⟩ else 0
  have hshift : ∀ i l, i < n → l < n → c i l = c (i + 1) (l + 1) := by
    intro i l hi hl
    have e1 := congrFun (LinearMap.congr_fun hS (Pi.single ⟨l, by omega⟩ 1)) ⟨n + 1 + i, by omega⟩
    simp only [Module.End.mul_apply, sEnd_single_lt K hl] at e1
    have e1' : φ (Pi.single ⟨n + 1 + l, by omega⟩ 1) ⟨n + 1 + i, by omega⟩ = c i l := by
      rw [e1]
      dsimp [sEnd, c]; rw [dif_pos (by omega), dif_pos ⟨by omega, by omega⟩]
      exact congrArg (φ (Pi.single ⟨l, by omega⟩ 1)) (Fin.ext (by dsimp; omega))
    have e2 := congrFun (LinearMap.congr_fun hT (Pi.single ⟨l + 1, by omega⟩ 1))
      ⟨n + 1 + i, by omega⟩
    simp only [Module.End.mul_apply, tEnd_single_succ K hl] at e2
    have e2' : φ (Pi.single ⟨n + 1 + l, by omega⟩ 1) ⟨n + 1 + i, by omega⟩ =
        c (i + 1) (l + 1) := by
      rw [e2]
      dsimp [tEnd, c]; rw [dif_pos (by omega), dif_pos ⟨by omega, by omega⟩]
      exact congrArg (φ (Pi.single ⟨l + 1, by omega⟩ 1)) (Fin.ext (by dsimp; omega))
    exact e1'.symm.trans e2'
  have htop : ∀ i, i < n → c i n = 0 := by
    intro i hi
    have e := congrFun (LinearMap.congr_fun hS (Pi.single ⟨n, by omega⟩ 1)) ⟨n + 1 + i, by omega⟩
    simp only [Module.End.mul_apply, sEnd_single_n, map_zero, Pi.zero_apply] at e
    dsimp [sEnd] at e; rw [dif_pos (by omega)] at e
    dsimp [c]; rw [dif_pos ⟨by omega, le_rfl⟩]
    convert e.symm using 2; ext; dsimp; omega
  have hleft : ∀ i, i < n → c (i + 1) 0 = 0 := by
    intro i hi
    have e := congrFun (LinearMap.congr_fun hT (Pi.single ⟨0, by omega⟩ 1)) ⟨n + 1 + i, by omega⟩
    simp only [Module.End.mul_apply, tEnd_single_zero, map_zero, Pi.zero_apply] at e
    dsimp [tEnd] at e; rw [dif_pos (by omega)] at e
    dsimp [c]; rw [dif_pos ⟨by omega, Nat.zero_le n⟩]
    convert e.symm using 2; ext; dsimp; omega
  have hdiag : ∀ i, i ≤ n → c i i = c 0 0 := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih => exact (hshift i i (by omega) (by omega)).symm.trans (ih (by omega))
  have hoff_gt : ∀ d i, i + d + 1 ≤ n → c (i + d + 1) i = 0 := by
    intro d i hle
    induction i with
    | zero => simpa using hleft d (by omega)
    | succ i ih =>
      rw [show i + 1 + d + 1 = (i + d + 1) + 1 by omega, ← hshift (i + d + 1) i (by omega)
        (by omega)]
      exact ih (by omega)
  have hoff_lt : ∀ d k, k ≤ n → d + 1 ≤ n - k → c (n - k - (d + 1)) (n - k) = 0 := by
    intro d k hk hd
    induction k with
    | zero => simpa using htop (n - (d + 1)) (by omega)
    | succ k ih =>
      have hs := hshift (n - (k + 1) - (d + 1)) (n - (k + 1)) (by omega) (by omega)
      rw [show n - (k + 1) - (d + 1) + 1 = n - k - (d + 1) by omega,
        show n - (k + 1) + 1 = n - k by omega] at hs
      exact hs.trans (ih (by omega) (by omega))
  have hc : ∀ i l, i ≤ n → l ≤ n → c i l = if i = l then c 0 0 else 0 := by
    intro i l hi hl
    by_cases heq : i = l
    · subst heq; simp [hdiag i hi]
    · rw [if_neg heq]
      rcases lt_or_gt_of_ne heq with hlt | hgt
      · have := hoff_lt (l - i - 1) (n - l) (by omega) (by omega)
        rwa [show n - (n - l) = l by omega, show l - (l - i - 1 + 1) = i by omega] at this
      · have := hoff_gt (i - l - 1) l (by omega)
        rwa [show l + (i - l - 1) + 1 = i by omega] at this
  have hB : ∀ (j : ℕ) (hj : j < n),
      φ (Pi.single ⟨n + 1 + j, by omega⟩ 1) = c 0 0 • Pi.single ⟨n + 1 + j, by omega⟩ 1 := by
    intro j hj
    have e := LinearMap.congr_fun hS (Pi.single ⟨j, by omega⟩ 1)
    simp only [Module.End.mul_apply, sEnd_single_lt K hj] at e
    rw [e]
    refine funext fun ⟨k, hk⟩ => ?_
    have hr : (c 0 0 • Pi.single (M := fun _ : Fin (2 * n + 1) => K)
        ⟨n + 1 + j, by omega⟩ 1) ⟨k, hk⟩ = c 0 0 * (if k = n + 1 + j then (1 : K) else 0) := by
      simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, Fin.ext_iff]
    rw [hr]
    change (if h1 : n + 1 ≤ k then φ (Pi.single ⟨j, by omega⟩ 1) ⟨k - (n + 1), by omega⟩ else 0) =
      _
    by_cases h1 : n + 1 ≤ k
    · rw [dif_pos h1]
      have hjl : j ≤ n := Nat.le_of_lt hj
      have hkl : k - (n + 1) ≤ n := by omega
      have hcj := hc (k - (n + 1)) j hkl hjl
      dsimp [c] at hcj; rw [dif_pos ⟨hkl, hjl⟩] at hcj
      rw [hcj]
      by_cases h2 : k = n + 1 + j
      · rw [if_pos h2, if_pos (by omega), mul_one]; simp [c]
      · rw [if_neg h2, if_neg (by omega), mul_zero]
    · rw [dif_neg h1, if_neg (by omega), mul_zero]
  have hzero_of_c0 :
      ∀ ψ : Module.End K (Fin (2 * n + 1) → K),
        (∀ (l : ℕ) (hl : l ≤ n) (i : ℕ) (hi : i ≤ n),
          ψ (Pi.single ⟨l, by omega⟩ 1) ⟨i, by omega⟩ = 0) →
        (∀ (j : ℕ) (hj : j < n), ψ (Pi.single ⟨n + 1 + j, by omega⟩ 1) = 0) →
        ψ * ψ = ψ → ψ = 0 := by
    intro ψ hlow hhi hψ2
    have hkill : ∀ v, (∀ i : Fin (2 * n + 1), i.val ≤ n → v i = 0) → ψ v = 0 := by
      intro v hv
      have hvsum : v = ∑ k : Fin (2 * n + 1), v k • Pi.single k 1 := by
        ext i; simp [Pi.single_apply]
      rw [hvsum, map_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k.val ≤ n
      · simp [hv k hk]
      · rw [map_smul]
        have : k = ⟨n + 1 + (k.val - (n + 1)), by omega⟩ := by ext; dsimp; omega
        rw [this, hhi (k.val - (n + 1)) (by omega), smul_zero]
    ext k i
    have hbasis : (ψ (Pi.single k 1)) i = 0 := by
      rw [← hψ2, Module.End.mul_apply]
      by_cases hk : k.val ≤ n
      · have hk' : k = ⟨k.val, k.isLt⟩ := rfl
        rw [hkill (ψ (Pi.single k 1)) fun a ha => hlow k.val hk a.val ha, Pi.zero_apply]
      · have hk' : k = ⟨n + 1 + (k.val - (n + 1)), by omega⟩ := by ext; dsimp; omega
        rw [hk', hhi (k.val - (n + 1)) (by omega), map_zero, Pi.zero_apply]
    exact hbasis
  have hlam : c 0 0 * c 0 0 = c 0 0 := by
    have e := congrFun (LinearMap.congr_fun hidem (Pi.single ⟨0, by omega⟩ 1)) ⟨0, by omega⟩
    rw [Module.End.mul_apply] at e
    have hvsum : φ (Pi.single ⟨0, by omega⟩ 1) =
        ∑ k : Fin (2 * n + 1), φ (Pi.single ⟨0, by omega⟩ 1) k • Pi.single k 1 := by
      ext i; simp [Pi.single_apply]
    conv_lhs at e => rw [hvsum, map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul] at e
    have hsum : ∑ k : Fin (2 * n + 1),
        φ (Pi.single ⟨0, by omega⟩ 1) k * φ (Pi.single k 1) ⟨0, by omega⟩ = c 0 0 * c 0 0 := by
      rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · simp [c]
      · intro k _ hne
        by_cases hk : k.val ≤ n
        · have : φ (Pi.single ⟨0, by omega⟩ 1) k = 0 := by
            have := hc k.val 0 hk (Nat.zero_le n)
            rw [if_neg (fun h => hne (Fin.ext h))] at this
            simpa [c, hk] using this
          rw [this, zero_mul]
        · have hk' : k = ⟨n + 1 + (k.val - (n + 1)), by omega⟩ := by ext; dsimp; omega
          rw [hk', hB (k.val - (n + 1)) (by omega), Pi.smul_apply, Pi.single_apply,
            if_neg (by intro he; have := congrArg Fin.val he; dsimp at this; omega),
            smul_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum] at e
    simpa [c] using e
  have h01 : c 0 0 = 0 ∨ c 0 0 = 1 := by
    have : c 0 0 * (c 0 0 - 1) = 0 := by linear_combination hlam
    rcases mul_eq_zero.mp this with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  rcases h01 with h0 | h1
  · refine Or.inl (hzero_of_c0 φ ?_ ?_ hidem)
    · intro l hl i hi
      have := hc i l hi hl
      rw [h0, ite_self] at this
      simpa [c, hi, hl] using this
    · intro j hj; rw [hB j hj, h0, zero_smul]
  · refine Or.inr ?_
    have hsub : (1 - φ) = 0 := by
      refine hzero_of_c0 (1 - φ) ?_ ?_ ?_
      · intro l hl i hi
        have := hc i l hi hl
        rw [h1] at this
        dsimp [c] at this; rw [dif_pos ⟨hi, hl⟩] at this
        change (Pi.single (M := fun _ : Fin (2 * n + 1) => K) ⟨l, by omega⟩ 1) ⟨i, by omega⟩ -
          φ (Pi.single ⟨l, by omega⟩ 1) ⟨i, by omega⟩ = 0
        rw [this, Pi.single_apply]
        by_cases hil : i = l
        · subst hil; simp
        · rw [if_neg (fun he => hil (congrArg Fin.val he)), if_neg hil, sub_zero]
      · intro j hj
        rw [LinearMap.sub_apply, Module.End.one_apply, hB j hj, h1, one_smul, sub_self]
      · rw [mul_sub, sub_mul, sub_mul, mul_one, one_mul, mul_one, hidem, sub_self, sub_zero]
    exact (sub_eq_zero.mp hsub).symm

omit [CharP K 2] in
lemma stringRep_isIndecomp (n : ℕ) : IsIndecompAction (stringRep K n) := by
  refine ⟨inferInstance, fun P Q hP hQ hPQ => ?_⟩
  let projP : (Fin (2 * n + 1) → K) →ₗ[K] P :=
    (LinearMap.fst K P Q).comp (Submodule.prodEquivOfIsCompl P Q hPQ).symm.toLinearMap
  let φ : Module.End K (Fin (2 * n + 1) → K) := P.subtype.comp projP
  have hφP : ∀ x ∈ P, φ x = x := fun x hx => by
    have he : Submodule.prodEquivOfIsCompl P Q hPQ (⟨x, hx⟩, 0) = x := by
      change x + 0 = x; exact add_zero x
    have hs := congrArg (LinearMap.fst K P Q)
      ((Submodule.prodEquivOfIsCompl P Q hPQ).symm_apply_apply (⟨x, hx⟩, (0 : Q)))
    rw [he] at hs
    exact congrArg Subtype.val hs
  have hφQ : ∀ x ∈ Q, φ x = 0 := fun x hx => by
    have he : Submodule.prodEquivOfIsCompl P Q hPQ (0, ⟨x, hx⟩) = x := by
      change 0 + x = x; exact zero_add x
    have hs := congrArg (LinearMap.fst K P Q)
      ((Submodule.prodEquivOfIsCompl P Q hPQ).symm_apply_apply ((0 : P), ⟨x, hx⟩))
    rw [he] at hs
    exact congrArg Subtype.val hs
  have hidem : φ * φ = φ :=
    LinearMap.ext fun x => hφP (φ x) (projP x).2
  have hcomm : ∀ g : A0 →+* ZMod 2, φ * stringRep K n g = stringRep K n g * φ := by
    intro g
    refine LinearMap.ext fun v => ?_
    have hsup : v ∈ P ⊔ Q := by rw [hPQ.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hsup with ⟨p, hp, q, hq, rfl⟩
    have hgp : stringRep K n g p ∈ P := hP g (Submodule.mem_map_of_mem hp)
    have hgq : stringRep K n g q ∈ Q := hQ g (Submodule.mem_map_of_mem hq)
    simp only [Module.End.mul_apply, map_add, hφP p hp, hφQ q hq, hφP _ hgp, hφQ _ hgq, map_zero,
      add_zero]
  have hS : φ * sEnd K n = sEnd K n * φ := by
    have h := hcomm (mkPoint2 1 0)
    have hs : stringRep K n (mkPoint2 1 0) = 1 + sEnd K n := by
      simp [stringRep, mkPoint2, x0, y0, zmodToK]
    rw [hs, mul_add, add_mul, mul_one, one_mul] at h
    exact add_left_cancel h
  have hT : φ * tEnd K n = tEnd K n * φ := by
    have h := hcomm (mkPoint2 0 1)
    have ht : stringRep K n (mkPoint2 0 1) = 1 + tEnd K n := by
      simp [stringRep, mkPoint2, x0, y0, zmodToK]
    rw [ht, mul_add, add_mul, mul_one, one_mul] at h
    exact add_left_cancel h
  rcases idempotent_comm_st_trivial K n φ hidem hS hT with h0 | h1
  · refine Or.inl ((Submodule.eq_bot_iff P).mpr fun x hx => ?_)
    rw [← hφP x hx, h0, LinearMap.zero_apply]
  · refine Or.inr ((Submodule.eq_bot_iff Q).mpr fun x hx => ?_)
    have := hφQ x hx
    rwa [h1, Module.End.one_apply] at this

end HellerReiner

lemma charP_algClosure_two : CharP (AlgebraicClosure (ZMod 2)) 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact charP_of_injective_algebraMap
    (RingHom.injective (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2)))) 2

theorem not_isFinitePointRepType_G0 : ¬ IsFinitePointRepType G0 (ZMod 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : CharP (AlgebraicClosure (ZMod 2)) 2 := charP_algClosure_two
  rintro ⟨m, d, ρ, _, hfin⟩
  let N : ℕ := ∑ i : Fin m, d i
  obtain ⟨i, e, _⟩ := hfin (2 * N + 1) (stringRep (AlgebraicClosure (ZMod 2)) N)
    (stringRep_isPointRep _ N) (stringRep_isIndecomp _ N)
  have hdim : 2 * N + 1 = d i := by
    simpa [Module.finrank_fin_fun] using e.finrank_eq
  have hle : d i ≤ N := Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) (Finset.mem_univ i)
  omega

/-! ### Section 4: `(G₀)₁` over `𝔽₂` has `Dist((G₀)₁) ≅ 𝔽₂[u] / (u⁴)` and finite rep type -/

section NilpotentJordan

variable {K : Type*} [Field K]

def jordanEnd (m : ℕ) : Module.End K (Fin m → K) where
  toFun v k := if hk : 1 ≤ k.val then v ⟨k.val - 1, by omega⟩ else 0
  map_add' u v := by ext k; dsimp; split_ifs <;> simp
  map_smul' c v := by ext k; dsimp; split_ifs <;> simp

lemma jordanEnd_pow_apply {m : ℕ} (r : ℕ) (v : Fin m → K) (k : Fin m) :
    ((jordanEnd (K := K) m ^ r) v) k =
      if hk : r ≤ k.val then v ⟨k.val - r, by omega⟩ else 0 := by
  induction r generalizing k with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', Module.End.mul_apply]
    change (if hk : 1 ≤ k.val then ((jordanEnd (K := K) m ^ r) v) ⟨k.val - 1, by omega⟩ else 0) = _
    by_cases h1 : 1 ≤ k.val
    · rw [dif_pos h1, ih]
      have hk1 : (⟨k.val - 1, by omega⟩ : Fin m).val = k.val - 1 := rfl
      by_cases h2 : r + 1 ≤ k.val
      · rw [dif_pos (by omega), dif_pos h2]; congr 1; exact Fin.ext (by dsimp; omega)
      · rw [dif_neg (by omega), dif_neg h2]
    · rw [dif_neg h1, dif_neg (by omega)]

lemma jordanEnd_pow_four (i : Fin 4) :
    (jordanEnd (K := K) (i.val + 1)) ^ 4 = 0 := by
  refine LinearMap.ext fun v => funext fun k => ?_
  rw [jordanEnd_pow_apply, LinearMap.zero_apply, Pi.zero_apply]
  split_ifs with h
  · omega
  · rfl

lemma jordanEnd_single_lt {m j : ℕ} (hj : j + 1 < m) :
    jordanEnd (K := K) m (Pi.single ⟨j, by omega⟩ 1) = Pi.single ⟨j + 1, hj⟩ 1 := by
  ext ⟨k, hk⟩
  simp only [jordanEnd, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, Fin.ext_iff]
  split_ifs with h1 h2 h3
  · rfl
  · omega
  · omega
  · rfl
  · omega
  · rfl

lemma jordanEnd_single_last {m : ℕ} (hm : 0 < m) :
    jordanEnd (K := K) m (Pi.single ⟨m - 1, by omega⟩ 1) = 0 := by
  ext ⟨k, hk⟩
  simp only [jordanEnd, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, Fin.ext_iff,
    Pi.zero_apply]
  split_ifs with h1 h2
  · omega
  · rfl
  · rfl

def cyclicSpan {V : Type*} [AddCommGroup V] [Module K V] (T : Module.End K V) (m : ℕ) (v : V) :
    Submodule K V :=
  Submodule.span K (Set.range fun j : Fin m => (T ^ j.val) v)

lemma cyclicSpan_invariant {V : Type*} [AddCommGroup V] [Module K V] (T : Module.End K V)
    {m : ℕ} (hTm : T ^ m = 0) (v : V) :
    (cyclicSpan T m v).map T ≤ cyclicSpan T m v := by
  rw [Submodule.map_le_iff_le_comap, cyclicSpan, Submodule.span_le]
  rintro _ ⟨⟨j, hj⟩, rfl⟩
  change T ((T ^ j) v) ∈ cyclicSpan T m v
  rw [show T ((T ^ j) v) = (T ^ (j + 1)) v by rw [pow_succ', Module.End.mul_apply]]
  by_cases hj' : j + 1 < m
  · exact Submodule.subset_span ⟨⟨j + 1, hj'⟩, rfl⟩
  · have heq : j + 1 = m := by omega
    rw [heq, hTm, LinearMap.zero_apply]
    exact zero_mem _

lemma cyclic_linearIndependent' {V : Type*} [AddCommGroup V] [Module K V] (T : Module.End K V)
    {m : ℕ} (hTm : T ^ m = 0) {v : V} (hv : (T ^ (m - 1)) v ≠ 0) :
    LinearIndependent K (fun j : Fin m => (T ^ j.val) v) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hall : ∀ r : ℕ, (hr : r < m) → c ⟨r, hr⟩ = 0 := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro hr
      have h := congrArg (T ^ (m - 1 - r)) hc
      simp only [map_sum, map_smul, map_zero, ← Module.End.mul_apply, ← pow_add] at h
      rw [Finset.sum_eq_single ⟨r, hr⟩] at h
      · rw [show m - 1 - r + r = m - 1 by omega] at h
        exact (smul_eq_zero.mp h).resolve_right hv
      · intro b _ hb
        have hne : b.val ≠ r := fun e => hb (Fin.ext e)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [show c b = c ⟨b.val, b.isLt⟩ from rfl, ih b.val hlt b.isLt, zero_smul]
        · have hzero : T ^ (m - 1 - r + b.val) = 0 := by
            rw [show m - 1 - r + b.val = (m - 1 - r + b.val - m) + m by omega, pow_add, hTm,
              mul_zero]
          rw [hzero, LinearMap.zero_apply, smul_zero]
      · intro h0; exact absurd (Finset.mem_univ _) h0
  exact fun j => hall j.val j.isLt

/-- Every maximal-index cyclic subspace of a nilpotent endomorphism admits an invariant
complement. -/
lemma exists_invariant_compl :
    ∀ (m : ℕ), 0 < m →
      ∀ {V : Type*} [AddCommGroup V] [Module K V] (T : Module.End K V),
        T ^ m = 0 → ∀ v : V, (T ^ (m - 1)) v ≠ 0 →
        ∃ Q : Submodule K V, Q.map T ≤ Q ∧ IsCompl (cyclicSpan (K := K) T m v) Q := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    intro V _ _ T hTm v hv
    by_cases hm0 : m = 0
    · subst hm0
      obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (cyclicSpan (K := K) T 1 v)
      have hT0 : T = 0 := by simpa using hTm
      refine ⟨Q, ?_, hQ⟩
      rw [hT0]
      rintro _ ⟨_, _, rfl⟩
      exact zero_mem Q
    · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
      let W : Submodule K V := LinearMap.range T
      have hWinv : ∀ x ∈ W, T x ∈ W := fun x _ => ⟨x, rfl⟩
      let TW : Module.End K W := T.restrict hWinv
      have hTW_pow : ∀ (r : ℕ) (w : W), ((TW ^ r) w : V) = (T ^ r) (w : V) := by
        intro r w
        induction r with
        | zero => rfl
        | succ r ihr =>
          rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
          exact congrArg T ihr
      have hTWm : TW ^ m = 0 := by
        ext ⟨_, u, rfl⟩
        rw [hTW_pow, LinearMap.zero_apply, ZeroMemClass.coe_zero, ← Module.End.mul_apply,
          ← pow_succ, hTm, LinearMap.zero_apply]
      let w₀ : W := ⟨T v, v, rfl⟩
      have hw₀ : (TW ^ (m - 1)) w₀ ≠ 0 := by
        intro h0
        have := congrArg Subtype.val h0
        rw [hTW_pow, ZeroMemClass.coe_zero] at this
        simp only [w₀, ← Module.End.mul_apply, ← pow_succ,
          show m - 1 + 1 = m by omega] at this
        exact hv (by simpa using this)
      obtain ⟨QW, hQW_inv, hQW_compl⟩ := ih hm_pos TW hTWm w₀ hw₀
      let QW' : Submodule K V := QW.map W.subtype
      have hQW'_inv : ∀ x ∈ QW', T x ∈ QW' := by
        rintro _ ⟨q, hq, rfl⟩
        exact ⟨TW q, hQW_inv (Submodule.mem_map_of_mem hq), rfl⟩
      let U : Submodule K V := QW'.comap T
      have hQW'_le_U : QW' ≤ U := fun x hx => hQW'_inv x hx
      let P : Submodule K V := cyclicSpan (K := K) T (m + 1) v
      have hmem_span : ∀ x ∈ P, ∃ c : Fin (m + 1) → K,
          x = ∑ j : Fin (m + 1), c j • (T ^ j.val) v := by
        intro x hx
        refine Submodule.span_induction ?_ ⟨0, by simp⟩ ?_ ?_ hx
        · rintro _ ⟨j, rfl⟩
          classical
          exact ⟨Pi.single j 1, by simp [Pi.single_apply]⟩
        · rintro _ _ _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
          exact ⟨c₁ + c₂, by simp [add_smul, Finset.sum_add_distrib]⟩
        · rintro a _ _ ⟨c, rfl⟩
          exact ⟨a • c, by simp [mul_smul, Finset.smul_sum]⟩
      have hPU_sup : P ⊔ U = ⊤ := by
        rw [eq_top_iff]
        intro x _
        have hTx : (⟨T x, x, rfl⟩ : W) ∈ cyclicSpan (K := K) TW m w₀ ⊔ QW := by
          rw [hQW_compl.sup_eq_top]; trivial
        rcases Submodule.mem_sup.mp hTx with ⟨pw, hpw, qw, hqw, hsum⟩
        have hpw_mem : ∃ c : Fin m → K,
            (pw : V) = ∑ j : Fin m, c j • (T ^ (j.val + 1)) v := by
          refine Submodule.span_induction ?_ ⟨0, by simp⟩ ?_ ?_ hpw
          · rintro _ ⟨j, rfl⟩
            classical
            refine ⟨Pi.single j 1, ?_⟩
            rw [hTW_pow]
            simp [w₀, Pi.single_apply, pow_succ, Module.End.mul_apply]
          · rintro _ _ _ _ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
            exact ⟨c₁ + c₂, by
              simp [Submodule.coe_add, h₁, h₂, add_smul, Finset.sum_add_distrib]⟩
          · rintro a _ _ ⟨c, hc⟩
            exact ⟨a • c, by simp [SetLike.val_smul, hc, mul_smul, Finset.smul_sum]⟩
        rcases hpw_mem with ⟨c, hc⟩
        let p : V := ∑ j : Fin m, c j • (T ^ j.val) v
        have hp : p ∈ P := Submodule.sum_mem _ fun j _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j.val, by omega⟩, rfl⟩)
        have hTp : T p = (pw : V) := by
          simp only [p, map_sum, map_smul, hc]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [pow_succ', Module.End.mul_apply]
        have hxu : x - p ∈ U := by
          change T (x - p) ∈ QW'
          rw [map_sub, hTp]
          have : T x - (pw : V) = (qw : V) := by
            have := congrArg Subtype.val hsum
            simp only [Submodule.coe_add] at this
            exact (eq_sub_iff_add_eq'.mpr this).symm
          rw [this]
          exact ⟨qw, hqw, rfl⟩
        have : x = p + (x - p) := by abel
        rw [this]
        exact Submodule.add_mem_sup hp hxu
      have hPU_disj_QW' : (P ⊓ U) ⊓ QW' = ⊥ := by
        rw [eq_bot_iff]
        rintro x ⟨⟨hxP, hxU⟩, hxQW'⟩
        rcases hmem_span x hxP with ⟨c, rfl⟩
        have hTx_in : T (∑ j : Fin (m + 1), c j • (T ^ j.val) v) ∈ QW' := hxU
        rcases hTx_in with ⟨q₁, hq₁, hq₁_eq⟩
        let pw₁ : W := ∑ j : Fin m, c ⟨j.val, by omega⟩ • (TW ^ j.val) w₀
        have hpw₁_val : (pw₁ : V) = T (∑ j : Fin (m + 1), c j • (T ^ j.val) v) := by
          rw [Fin.sum_univ_castSucc, map_add, map_sum]
          have hlast : T (c (Fin.last m) • (T ^ (Fin.last m).val) v) = 0 := by
            rw [map_smul, Fin.val_last, ← Module.End.mul_apply, ← pow_succ', hTm,
              LinearMap.zero_apply, smul_zero]
          rw [hlast, add_zero]
          simp only [pw₁, Submodule.coe_sum, SetLike.val_smul, hTW_pow, map_smul]
          refine Finset.sum_congr rfl fun j _ => ?_
          congr 1
          change (T ^ j.val) (T v) = T ((T ^ j.val) v)
          rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply]
        have hpw₁_eq : pw₁ = q₁ := Subtype.ext (hpw₁_val.trans hq₁_eq.symm)
        have hpw₁_zero : pw₁ = 0 := by
          have : pw₁ ∈ cyclicSpan (K := K) TW m w₀ ⊓ QW :=
            ⟨Submodule.sum_mem _ fun j _ =>
                Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩),
              hpw₁_eq ▸ hq₁⟩
          rwa [hQW_compl.inf_eq_bot, Submodule.mem_bot] at this
        have hli := cyclic_linearIndependent' (K := K) TW hTWm hw₀
        have hc_zero : ∀ j : Fin m, c ⟨j.val, by omega⟩ = 0 :=
          Fintype.linearIndependent_iff.mp hli (fun j => c ⟨j.val, by omega⟩) hpw₁_zero
        have hsum_last :
            ∑ j : Fin (m + 1), c j • (T ^ j.val) v = c (Fin.last m) • (T ^ m) v := by
          rw [Fin.sum_univ_castSucc]
          have : ∑ j : Fin m, c j.castSucc • (T ^ j.castSucc.val) v = 0 :=
            Finset.sum_eq_zero fun j _ => by
              have hcz : c j.castSucc = 0 := hc_zero j
              rw [hcz, zero_smul]
          rw [this, zero_add, Fin.val_last]
        rw [hsum_last] at hxQW' ⊢
        rcases hxQW' with ⟨q₂, hq₂, hq₂_eq⟩
        let pw₂ : W := c (Fin.last m) • (TW ^ (m - 1)) w₀
        have hpw₂_val : (pw₂ : V) = c (Fin.last m) • (T ^ m) v := by
          simp only [pw₂, SetLike.val_smul, hTW_pow, w₀, ← Module.End.mul_apply, ← pow_succ,
            show m - 1 + 1 = m by omega]
        have hpw₂_eq : pw₂ = q₂ := Subtype.ext (hpw₂_val.trans hq₂_eq.symm)
        have : pw₂ ∈ cyclicSpan (K := K) TW m w₀ ⊓ QW :=
          ⟨Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨m - 1, by omega⟩, rfl⟩),
            hpw₂_eq ▸ hq₂⟩
        rw [hQW_compl.inf_eq_bot, Submodule.mem_bot] at this
        rw [← hpw₂_val, this, ZeroMemClass.coe_zero]
        exact zero_mem ⊥
      -- Extend `QW'` inside `U` to a complement `Q` of `P ⊓ U` in `U`.
      let QW_U : Submodule K U := QW'.comap U.subtype
      let PU_U : Submodule K U := (P ⊓ U).comap U.subtype
      let qmap : U →ₗ[K] U ⧸ QW_U := Submodule.mkQ QW_U
      obtain ⟨Cbar, hCbar⟩ := Submodule.exists_isCompl (PU_U.map qmap)
      let Q_U : Submodule K U := Cbar.comap qmap
      let Q : Submodule K V := Q_U.map U.subtype
      have hQ_le_U : Q ≤ U := by rintro _ ⟨u, _, rfl⟩; exact u.2
      have hQW'_le_Q : QW' ≤ Q := fun x hx =>
        ⟨⟨x, hQW'_le_U hx⟩, by
          change qmap ⟨x, hQW'_le_U hx⟩ ∈ Cbar
          have : qmap ⟨x, hQW'_le_U hx⟩ = 0 :=
            (Submodule.Quotient.mk_eq_zero QW_U).mpr hx
          rw [this]; exact zero_mem Cbar, rfl⟩
      have hQ_inv : Q.map T ≤ Q := by
        rintro _ ⟨x, hx, rfl⟩
        exact hQW'_le_Q (hQ_le_U hx)
      have hPQ_inf : P ⊓ Q = ⊥ := by
        rw [eq_bot_iff]
        rintro x ⟨hxP, ⟨u, huQ, rfl⟩⟩
        have huPU : u ∈ PU_U := ⟨hxP, u.2⟩
        have hq0 : qmap u = 0 := by
          have : qmap u ∈ PU_U.map qmap ⊓ Cbar := ⟨Submodule.mem_map_of_mem huPU, huQ⟩
          rwa [hCbar.inf_eq_bot, Submodule.mem_bot] at this
        have huQW : (u : V) ∈ QW' := (Submodule.Quotient.mk_eq_zero QW_U).mp hq0
        have : (u : V) ∈ (P ⊓ U) ⊓ QW' := ⟨⟨hxP, u.2⟩, huQW⟩
        rwa [hPU_disj_QW'] at this
      have hPQ_sup : P ⊔ Q = ⊤ := by
        rw [eq_top_iff, ← hPU_sup]
        refine sup_le le_sup_left ?_
        intro x hxU
        have hmem : qmap ⟨x, hxU⟩ ∈ PU_U.map qmap ⊔ Cbar := by rw [hCbar.sup_eq_top]; trivial
        rcases Submodule.mem_sup.mp hmem with ⟨_, ⟨u₁, hu₁, rfl⟩, cbar, hcbar, heq⟩
        obtain ⟨u₂, rfl⟩ := Submodule.Quotient.mk_surjective QW_U cbar
        have hdiff : qmap (⟨x, hxU⟩ - u₁ - u₂) = 0 := by
          simp only [map_sub]
          change qmap ⟨x, hxU⟩ - qmap u₁ - Submodule.Quotient.mk u₂ = 0
          rw [← heq]; abel
        have hw : ((⟨x, hxU⟩ - u₁ - u₂ : U) : V) ∈ QW' :=
          (Submodule.Quotient.mk_eq_zero QW_U).mp hdiff
        have hq : (u₂ : V) + ((⟨x, hxU⟩ - u₁ - u₂ : U) : V) ∈ Q :=
          add_mem ⟨u₂, hcbar, rfl⟩ (hQW'_le_Q hw)
        have hx_eq : x = (u₁ : V) + ((u₂ : V) + ((⟨x, hxU⟩ - u₁ - u₂ : U) : V)) := by
          simp only [Submodule.coe_sub]; abel
        rw [hx_eq]
        exact Submodule.add_mem_sup hu₁.1 hq
      exact ⟨Q, hQ_inv, IsCompl.of_eq hPQ_inf hPQ_sup⟩

lemma nilpotent_four_indecomp_iso_jordan {n : ℕ} (T : Module.End K (Fin n → K))
    (hT4 : T ^ 4 = 0) (hnt : Nontrivial (Fin n → K))
    (hind : ∀ P Q : Submodule K (Fin n → K),
      P.map T ≤ P → Q.map T ≤ Q → IsCompl P Q → P = ⊥ ∨ Q = ⊥) :
    ∃ (i : Fin 4) (e : (Fin n → K) ≃ₗ[K] (Fin (i.val + 1) → K)),
      ∀ v, e (T v) = jordanEnd (i.val + 1) (e v) := by
  classical
  have hex : ∃ m : ℕ, T ^ m = 0 := ⟨4, hT4⟩
  let m := Nat.find hex
  have hTm : T ^ m = 0 := Nat.find_spec hex
  have hm_le : m ≤ 4 := Nat.find_min' hex hT4
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0, pow_zero] at hTm
    obtain ⟨v, hv⟩ := exists_ne (0 : Fin n → K)
    exact hv (by simpa using LinearMap.congr_fun hTm v)
  have hnot : T ^ (m - 1) ≠ 0 := Nat.find_min hex (by omega)
  have hexv : ∃ v : Fin n → K, (T ^ (m - 1)) v ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hnot (LinearMap.ext hall)
  rcases hexv with ⟨v, hv⟩
  obtain ⟨Q, hQinv, hcompl⟩ := exists_invariant_compl (K := K) m hm_pos T hTm v hv
  have hPne : cyclicSpan (K := K) T m v ≠ ⊥ := by
    intro hbot
    have hv0 : v = 0 := by
      have : v ∈ cyclicSpan (K := K) T m v :=
        Submodule.subset_span ⟨⟨0, hm_pos⟩, by simp⟩
      rwa [hbot, Submodule.mem_bot] at this
    exact hv (by rw [hv0, map_zero])
  have hQbot : Q = ⊥ :=
    (hind _ Q (cyclicSpan_invariant T hTm v) hQinv hcompl).resolve_left hPne
  have hPtop : cyclicSpan (K := K) T m v = ⊤ := by
    simpa [hQbot] using hcompl.sup_eq_top
  have hli := cyclic_linearIndependent' (K := K) T hTm hv
  let b : Module.Basis (Fin m) K (Fin n → K) :=
    Module.Basis.mk hli (by change ⊤ ≤ cyclicSpan T m v; rw [hPtop])
  let idx : Fin 4 := ⟨m - 1, by omega⟩
  have hidx : idx.val + 1 = m := by dsimp [idx]; omega
  let castEquiv : (Fin m → K) ≃ₗ[K] (Fin (idx.val + 1) → K) :=
    LinearEquiv.funCongrLeft K K (finCongr hidx)
  let e : (Fin n → K) ≃ₗ[K] (Fin (idx.val + 1) → K) := b.equivFun.trans castEquiv
  refine ⟨idx, e, ?_⟩
  have hrel : ∀ j : Fin m, e (T (b j)) = jordanEnd (idx.val + 1) (e (b j)) := by
    intro ⟨j, hj⟩
    have hbj : b ⟨j, hj⟩ = (T ^ j) v := Module.Basis.mk_apply hli _ ⟨j, hj⟩
    have heb : ∀ r : Fin m, e (b r) = Pi.single ⟨r.val, by omega⟩ 1 := by
      intro r
      ext k
      change b.repr (b r) (finCongr hidx k) = _
      rw [Module.Basis.repr_self, Finsupp.single_apply, Pi.single_apply]
      by_cases hrk : r.val = k.val
      · rw [if_pos (Fin.ext hrk), if_pos (Fin.ext hrk.symm)]
      · rw [if_neg (fun h => hrk (congrArg Fin.val h)),
          if_neg (fun h => hrk (congrArg Fin.val h).symm)]
    rw [heb ⟨j, hj⟩]
    by_cases hj1 : j + 1 < m
    · have hTb : T (b ⟨j, hj⟩) = b ⟨j + 1, hj1⟩ := by
        rw [hbj, Module.Basis.mk_apply, pow_succ', Module.End.mul_apply]
      rw [hTb, heb ⟨j + 1, hj1⟩, jordanEnd_single_lt (show j + 1 < idx.val + 1 by omega)]
    · have hTb : T (b ⟨j, hj⟩) = 0 := by
        rw [hbj, ← Module.End.mul_apply, ← pow_succ', show j + 1 = m by omega, hTm,
          LinearMap.zero_apply]
      rw [hTb, map_zero]
      have hj_eq : j = idx.val := by dsimp [idx]; omega
      have hjeq : (⟨j, by omega⟩ : Fin (idx.val + 1)) =
          ⟨idx.val + 1 - 1, Nat.sub_lt (Nat.succ_pos idx.val) Nat.one_pos⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hjeq, jordanEnd_single_last (Nat.succ_pos idx.val)]
  intro u
  have husum : u = ∑ j : Fin m, b.repr u j • b j := (b.sum_repr u).symm
  rw [husum, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [map_smul, hrel j]

end NilpotentJordan

section FrobKernelG0

abbrev K2 : Type := AlgebraicClosure (ZMod 2)

noncomputable def e0 : Fin 2 →₀ ℕ := Finsupp.single 0 1
noncomputable def e1 : Fin 2 →₀ ℕ := Finsupp.single 1 1

noncomputable def expOfFin4 : Fin 4 → (Fin 2 →₀ ℕ)
  | 0 => 0
  | 1 => e0
  | 2 => e1
  | 3 => e0 + e1

noncomputable def sqIdeal : Ideal (PK K2) :=
  Ideal.span {(X 0 : PK K2) ^ 2, (X 1 : PK K2) ^ 2}

lemma monomial_mem_sqIdeal {s : Fin 2 →₀ ℕ} (hs : 2 ≤ s 0 ∨ 2 ≤ s 1) :
    monomial s (1 : K2) ∈ sqIdeal := by
  rcases hs with h0 | h1
  · let t : Fin 2 →₀ ℕ := s - Finsupp.single 0 2
    have hst : Finsupp.single 0 2 + t = s := by
      ext i; fin_cases i
      · simp [t]; omega
      · simp [t]
    have heq : monomial s (1 : K2) = (X 0 : PK K2) ^ 2 * monomial t 1 := by
      have hx : (X 0 : PK K2) ^ 2 = monomial (Finsupp.single 0 2) 1 := by
        rw [sq, X, monomial_mul, one_mul, ← Finsupp.single_add]
      rw [hx, monomial_mul, one_mul, hst]
    rw [heq]
    exact Ideal.mul_mem_right _ sqIdeal (Ideal.subset_span (by simp))
  · let t : Fin 2 →₀ ℕ := s - Finsupp.single 1 2
    have hst : Finsupp.single 1 2 + t = s := by
      ext i; fin_cases i
      · simp [t]
      · simp [t]; omega
    have heq : monomial s (1 : K2) = (X 1 : PK K2) ^ 2 * monomial t 1 := by
      have hx : (X 1 : PK K2) ^ 2 = monomial (Finsupp.single 1 2) 1 := by
        rw [sq, X, monomial_mul, one_mul, ← Finsupp.single_add]
      rw [hx, monomial_mul, one_mul, hst]
    rw [heq]
    exact Ideal.mul_mem_right _ sqIdeal (Ideal.subset_span (by simp))

lemma lcoeff_sqIdeal_eq_zero {p : PK K2} (hp : p ∈ sqIdeal) (j : Fin 4) :
    lcoeff K2 (expOfFin4 j) p = 0 := by
  have hsmall : (expOfFin4 j) 0 < 2 ∧ (expOfFin4 j) 1 < 2 := by
    fin_cases j <;> simp [expOfFin4, e0, e1]
  rw [sqIdeal, Ideal.mem_span_pair] at hp
  rcases hp with ⟨a, b, rfl⟩
  simp only [map_add, lcoeff_apply]
  have ha : coeff (expOfFin4 j) ((X 0 : PK K2) ^ 2 * a) = 0 := by
    rw [a.as_sum, Finset.mul_sum, coeff_sum]
    refine Finset.sum_eq_zero fun s _ => ?_
    have : (X 0 : PK K2) ^ 2 * monomial s (coeff s a) =
        monomial (Finsupp.single 0 2 + s) (coeff s a) := by
      have hx : (X 0 : PK K2) ^ 2 = monomial (Finsupp.single 0 2) 1 := by
        rw [sq, X, monomial_mul, one_mul, ← Finsupp.single_add]
      rw [hx, monomial_mul, one_mul]
    rw [this, coeff_monomial, if_neg]
    intro heq
    have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
    simp at this; omega
  have hb : coeff (expOfFin4 j) ((X 1 : PK K2) ^ 2 * b) = 0 := by
    rw [b.as_sum, Finset.mul_sum, coeff_sum]
    refine Finset.sum_eq_zero fun s _ => ?_
    have : (X 1 : PK K2) ^ 2 * monomial s (coeff s b) =
        monomial (Finsupp.single 1 2 + s) (coeff s b) := by
      have hx : (X 1 : PK K2) ^ 2 = monomial (Finsupp.single 1 2) 1 := by
        rw [sq, X, monomial_mul, one_mul, ← Finsupp.single_add]
      rw [hx, monomial_mul, one_mul]
    rw [this, coeff_monomial, if_neg]
    intro heq
    have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
    simp at this; omega
  rw [mul_comm a, mul_comm b, ha, hb, add_zero]

lemma frobIdeal_le_comap_sqIdeal :
    ∀ x ∈ G0.frobIdeal 2 K2, baseEquiv K2 x ∈ sqIdeal := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : CharP K2 2 := charP_algClosure_two
  have : CharP (PK K2) 2 :=
    charP_of_injective_algebraMap (C_injective (Fin 2) K2) 2
  let J : Ideal (K2 ⊗[ℤ] A0) := sqIdeal.comap (baseEquiv K2).toRingHom
  change G0.frobIdeal 2 K2 ≤ J
  rw [AffineGroupSchemeOverZ.frobIdeal, Ideal.span_le]
  rintro _ ⟨a, ha, rfl⟩
  change baseEquiv K2 (a ^ 2) ∈ sqIdeal
  rw [map_pow]
  set p : PK K2 := baseEquiv K2 a
  have hp0 : coeff 0 p = 0 := by
    have h1 : G0.baseCounit K2 a = 0 := ha
    have h2 : epsK K2 p = 0 := by
      rw [← baseCounit_conj K2 p]
      simpa [p] using h1
    have := LinearMap.congr_fun (epsK_eq_lcoeff_zero K2) p
    simpa [lcoeff_apply, h2] using this.symm
  have hsum_sq : ∀ (S : Finset (Fin 2 →₀ ℕ)) (g : (Fin 2 →₀ ℕ) → PK K2),
      (∑ s ∈ S, g s) ^ 2 = ∑ s ∈ S, g s ^ 2 := fun S g => by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih => rw [Finset.sum_insert ha, add_pow_char, ih, Finset.sum_insert ha]
  rw [p.as_sum, hsum_sq]
  refine Submodule.sum_mem sqIdeal fun s hs => ?_
  have hsne : s ≠ 0 := fun h => by
    subst h; exact (Finsupp.mem_support_iff.mp hs) hp0
  have hge : 2 ≤ (s + s) 0 ∨ 2 ≤ (s + s) 1 := by
    have : s 0 ≠ 0 ∨ s 1 ≠ 0 := by
      by_contra h; push Not at h
      exact hsne (Finsupp.ext fun i => by fin_cases i <;> simp_all)
    simp only [Finsupp.add_apply]; omega
  have hsq : monomial s (coeff s p) ^ 2 = C (coeff s p ^ 2) * monomial (s + s) 1 := by
    rw [sq, monomial_mul, ← sq, C_mul_monomial, mul_one]
  rw [hsq]
  exact Ideal.mul_mem_left sqIdeal _ (monomial_mem_sqIdeal hge)

lemma comap_sqIdeal_le_frobIdeal :
    ∀ p ∈ sqIdeal, (baseEquiv K2).symm p ∈ G0.frobIdeal 2 K2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro p hp
  have hx : ∀ i : Fin 2, (baseEquiv K2).symm ((X i : PK K2) ^ 2) ∈ G0.frobIdeal 2 K2 := by
    intro i
    rw [map_pow]
    refine Ideal.subset_span ⟨(baseEquiv K2).symm (X i), ?_, rfl⟩
    change G0.baseCounit K2 ((baseEquiv K2).symm (X i)) = 0
    rw [baseCounit_conj]
    fin_cases i <;> simp [epsK]
  rw [sqIdeal, Ideal.mem_span_pair] at hp
  rcases hp with ⟨a, b, rfl⟩
  rw [map_add, map_mul, map_mul]
  exact add_mem (Ideal.mul_mem_left _ _ (hx 0)) (Ideal.mul_mem_left _ _ (hx 1))

noncomputable def deltaFunc (j : Fin 4) : Module.Dual K2 (K2 ⊗[ℤ] A0) :=
  (lcoeff K2 (expOfFin4 j)).comp (baseEquiv K2).toLinearMap

noncomputable def dualBasis (j : Fin 4) : Module.Dual K2 (G0.FrobCoord 2 K2) :=
  Submodule.liftQ ((G0.frobIdeal 2 K2).restrictScalars K2) (deltaFunc j) fun x hx =>
    LinearMap.mem_ker.mpr (lcoeff_sqIdeal_eq_zero (frobIdeal_le_comap_sqIdeal x hx) j)

lemma pullDual_dualBasis (j : Fin 4) : G0.pullDual 2 (dualBasis j) = deltaFunc j :=
  LinearMap.ext fun _ => rfl

noncomputable def coordBasis (j : Fin 4) : G0.FrobCoord 2 K2 :=
  (Ideal.Quotient.mkₐ K2 (G0.frobIdeal 2 K2)).toLinearMap ((baseEquiv K2).symm (monomial (expOfFin4 j) 1))

lemma coord_decomp (z : G0.FrobCoord 2 K2) :
    z = ∑ j : Fin 4, dualBasis j z • coordBasis j := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  let p : PK K2 := baseEquiv K2 x
  have hdiff : p - ∑ j : Fin 4, coeff (expOfFin4 j) p • monomial (expOfFin4 j) 1 ∈ sqIdeal := by
    have hsub : p - ∑ j : Fin 4, coeff (expOfFin4 j) p • monomial (expOfFin4 j) 1 =
        ∑ s ∈ p.support.filter (fun s => 2 ≤ s 0 ∨ 2 ≤ s 1), monomial s (coeff s p) := by
      classical
      let B : Finset (Fin 2 →₀ ℕ) := Finset.univ.image expOfFin4
      have hinj : Function.Injective expOfFin4 := by
        intro a b hab
        have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hab
        have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) hab
        fin_cases a <;> fin_cases b <;> simp [expOfFin4, e0, e1] at h0 h1 ⊢
      have hmemB : ∀ s : Fin 2 →₀ ℕ, s ∈ B ↔ s 0 < 2 ∧ s 1 < 2 := by
        intro s
        simp only [B, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, rfl⟩; fin_cases j <;> simp [expOfFin4, e0, e1]
        · rintro ⟨h0, h1⟩
          match hs0 : s 0, hs1 : s 1 with
          | 0, 0 => exact ⟨0, Finsupp.ext fun i => by fin_cases i <;> simp [expOfFin4, hs0, hs1]⟩
          | 1, 0 =>
            exact ⟨1, Finsupp.ext fun i => by fin_cases i <;> simp [expOfFin4, e0, hs0, hs1]⟩
          | 0, 1 =>
            exact ⟨2, Finsupp.ext fun i => by fin_cases i <;> simp [expOfFin4, e1, hs0, hs1]⟩
          | 1, 1 =>
            exact ⟨3, Finsupp.ext fun i => by fin_cases i <;> simp [expOfFin4, e0, e1, hs0, hs1]⟩
          | _ + 2, _ => omega
          | _, _ + 2 => omega
      have hBsum : ∑ j : Fin 4, coeff (expOfFin4 j) p • monomial (expOfFin4 j) (1 : K2) =
          ∑ s ∈ p.support.filter (fun s => s ∈ B), monomial s (coeff s p) := by
        rw [← Finset.sum_image (f := fun s => coeff s p • monomial s (1 : K2))
          (fun a _ b _ h => hinj h)]
        have hsm : ∀ s : Fin 2 →₀ ℕ, coeff s p • monomial s (1 : K2) = monomial s (coeff s p) :=
          fun s => by rw [smul_monomial, smul_eq_mul, mul_one]
        simp_rw [hsm]
        refine (Finset.sum_subset (fun s hs => (Finset.mem_filter.mp hs).2) ?_).symm
        intro s hsB hnot
        have : s ∉ p.support := fun hsp => hnot (Finset.mem_filter.mpr ⟨hsp, hsB⟩)
        have hc0 : coeff s p = 0 := notMem_support_iff.mp this
        rw [hc0, monomial_zero]
      rw [hBsum]
      conv_lhs => enter [1]; rw [p.as_sum]
      have hfilt : p.support.filter (fun s => 2 ≤ s 0 ∨ 2 ≤ s 1) =
          p.support.filter (fun s => s ∉ B) := by
        ext s; simp only [Finset.mem_filter, hmemB]; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
      rw [hfilt, sub_eq_iff_eq_add, add_comm, Finset.sum_filter_add_sum_filter_not]
    rw [hsub]
    refine Submodule.sum_mem sqIdeal fun s hs => ?_
    have hsm : monomial s (coeff s p) = C (coeff s p) * monomial s 1 := by
      rw [C_mul_monomial, mul_one]
    rw [hsm]
    exact Ideal.mul_mem_left sqIdeal _ (monomial_mem_sqIdeal (Finset.mem_filter.mp hs).2)
  have hmem := comap_sqIdeal_le_frobIdeal _ hdiff
  let mkL := (Ideal.Quotient.mkₐ K2 (G0.frobIdeal 2 K2)).toLinearMap
  have hq0 : mkL ((baseEquiv K2).symm p -
      ∑ j : Fin 4, coeff (expOfFin4 j) p • (baseEquiv K2).symm (monomial (expOfFin4 j) 1)) = 0 := by
    change Ideal.Quotient.mk (G0.frobIdeal 2 K2) _ = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    simpa [map_sub, map_sum, map_smul] using hmem
  rw [map_sub, sub_eq_zero, (baseEquiv K2).symm_apply_apply, map_sum] at hq0
  change mkL x = _
  rw [hq0]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul]
  have hd : dualBasis j (Ideal.Quotient.mk (G0.frobIdeal 2 K2) x) = coeff (expOfFin4 j) p := rfl
  rw [hd]; rfl

lemma dual_decomp (φ : Module.Dual K2 (G0.FrobCoord 2 K2)) :
    φ = ∑ j : Fin 4, φ (coordBasis j) • dualBasis j := by
  refine LinearMap.ext fun z => ?_
  conv_lhs => rw [coord_decomp z]
  simp [map_sum, map_smul, mul_comm]

lemma dualBasis_zero_pull :
    G0.pullDual 2 (dualBasis 0) = (G0.baseCounit K2).toLinearMap := by
  refine LinearMap.ext fun x => ?_
  rw [pullDual_dualBasis]
  change lcoeff K2 0 (baseEquiv K2 x) = G0.baseCounit K2 x
  rw [← epsK_eq_lcoeff_zero K2]
  change epsK K2 (baseEquiv K2 x) = G0.baseCounit K2 x
  rw [← baseCounit_conj K2 (baseEquiv K2 x), (baseEquiv K2).symm_apply_apply]

lemma convMul_deltaFunc_apply (i j : Fin 4) (p : PK K2) :
    G0.convMul (deltaFunc i) (deltaFunc j) ((baseEquiv K2).symm p) =
      TensorProduct.lid K2 K2
        (TensorProduct.map (lcoeff K2 (expOfFin4 i)) (lcoeff K2 (expOfFin4 j)) (deltaK K2 p)) := by
  have heq :
      TensorProduct.map (deltaFunc i) (deltaFunc j) (G0.baseComul K2 ((baseEquiv K2).symm p)) =
        TensorProduct.map (lcoeff K2 (expOfFin4 i)) (lcoeff K2 (expOfFin4 j)) (deltaK K2 p) := by
    rw [← baseComul_conj K2 p]
    change (TensorProduct.map (deltaFunc i) (deltaFunc j)) _ =
      ((TensorProduct.map (lcoeff K2 (expOfFin4 i)) (lcoeff K2 (expOfFin4 j))).comp
        (TensorProduct.map (baseEquiv K2).toLinearMap (baseEquiv K2).toLinearMap)) _
    rw [← TensorProduct.map_comp]
    rfl
  simpa [AffineGroupSchemeOverZ.convMul] using congrArg (TensorProduct.lid K2 K2) heq

lemma map_lcoeff_kill_sqIdeal (i j : Fin 4) :
    let kill : PK K2 ⊗[K2] PK K2 →ₗ[K2] K2 :=
      (TensorProduct.lid K2 K2).toLinearMap.comp
        (TensorProduct.map (lcoeff K2 (expOfFin4 i)) (lcoeff K2 (expOfFin4 j)))
    ∀ (z : PK K2 ⊗[K2] PK K2) (q : PK K2), q ∈ sqIdeal →
      kill (z * (q ⊗ₜ[K2] 1)) = 0 ∧ kill (z * (1 ⊗ₜ[K2] q)) = 0 := by
  intro kill z q hq
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    have ha := lcoeff_sqIdeal_eq_zero (Ideal.mul_mem_left sqIdeal a hq) i
    have hb := lcoeff_sqIdeal_eq_zero (Ideal.mul_mem_left sqIdeal b hq) j
    constructor
    · rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      simp only [kill, LinearMap.comp_apply, TensorProduct.map_tmul, ha, TensorProduct.zero_tmul,
        map_zero]
    · rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      simp only [kill, LinearMap.comp_apply, TensorProduct.map_tmul, hb, TensorProduct.tmul_zero,
        map_zero]
  | add _ _ ih1 ih2 =>
    simp only [add_mul, map_add, ih1.1, ih2.1, ih1.2, ih2.2, add_zero, and_self]

lemma deltaK_char2_X1 :
    deltaK K2 (X 1) = (X 1 : PK K2) ⊗ₜ[K2] 1 + 1 ⊗ₜ[K2] (X 1 : PK K2) +
      (X 0 : PK K2) ⊗ₜ[K2] (X 0 : PK K2) +
      ((X 0 : PK K2) ^ 2) ⊗ₜ[K2] ((X 0 : PK K2) ^ 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : CharP K2 2 := charP_algClosure_two
  have h2 : (2 : PK K2 ⊗[K2] PK K2) = 0 := by
    rw [← map_ofNat (algebraMap K2 (PK K2 ⊗[K2] PK K2)) 2,
      show (2 : K2) = 0 by exact_mod_cast CharP.cast_eq_zero K2 2, map_zero]
  have h3 : -(3 : PK K2 ⊗[K2] PK K2) = 1 := by
    have h31 : (3 : PK K2 ⊗[K2] PK K2) = 2 + 1 := by norm_num
    have h11 : (1 : PK K2 ⊗[K2] PK K2) + 1 = 0 := by rw [one_add_one_eq_two]; exact h2
    rw [h31, h2, zero_add, neg_eq_iff_add_eq_zero]; exact h11
  have hd1 : deltaK K2 (X 1) = (X 1 : PK K2) ⊗ₜ[K2] 1 + 1 ⊗ₜ[K2] (X 1 : PK K2) +
      cocycle ((X 0 : PK K2) ⊗ₜ[K2] 1) (1 ⊗ₜ[K2] (X 0 : PK K2)) := by simp [deltaK]
  rw [hd1]
  unfold cocycle
  have ht1 : (2 : PK K2 ⊗[K2] PK K2) * ((X 0 : PK K2) ⊗ₜ[K2] 1) ^ 3 * (1 ⊗ₜ[K2] (X 0 : PK K2)) =
      0 := by rw [h2, zero_mul, zero_mul]
  have ht2 : (2 : PK K2 ⊗[K2] PK K2) * ((X 0 : PK K2) ⊗ₜ[K2] 1) * (1 ⊗ₜ[K2] (X 0 : PK K2)) ^ 3 =
      0 := by rw [h2, zero_mul, zero_mul]
  have ht3 : -((3 : PK K2 ⊗[K2] PK K2) * ((X 0 : PK K2) ⊗ₜ[K2] 1) ^ 2 *
        ((1 : PK K2) ⊗ₜ[K2] (X 0 : PK K2)) ^ 2) =
      ((X 0 : PK K2) ^ 2) ⊗ₜ[K2] ((X 0 : PK K2) ^ 2) := by
    calc -((3 : PK K2 ⊗[K2] PK K2) * ((X 0 : PK K2) ⊗ₜ[K2] 1) ^ 2 *
            ((1 : PK K2) ⊗ₜ[K2] (X 0 : PK K2)) ^ 2)
        = (-(3 : PK K2 ⊗[K2] PK K2)) * (((X 0 : PK K2) ⊗ₜ[K2] 1) ^ 2 *
            ((1 : PK K2) ⊗ₜ[K2] (X 0 : PK K2)) ^ 2) := by ring
      _ = ((X 0 : PK K2) ^ 2) ⊗ₜ[K2] ((X 0 : PK K2) ^ 2) := by
        rw [h3, one_mul, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have ht0 : ((X 0 : PK K2) ⊗ₜ[K2] 1) * (1 ⊗ₜ[K2] (X 0 : PK K2)) =
      (X 0 : PK K2) ⊗ₜ[K2] (X 0 : PK K2) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [ht1, sub_zero, ht2, sub_zero, ht0, sub_eq_add_neg, ht3]
  abel

lemma convMul_kill_sqIdeal (i j : Fin 4) {p : PK K2} (hp : p ∈ sqIdeal) :
    G0.convMul (deltaFunc i) (deltaFunc j) ((baseEquiv K2).symm p) = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : CharP K2 2 := charP_algClosure_two
  have h2 : (2 : PK K2 ⊗[K2] PK K2) = 0 := by
    rw [← map_ofNat (algebraMap K2 (PK K2 ⊗[K2] PK K2)) 2,
      show (2 : K2) = 0 by exact_mod_cast CharP.cast_eq_zero K2 2, map_zero]
  have hadd_sq : ∀ u v : PK K2 ⊗[K2] PK K2, (u + v) ^ 2 = u ^ 2 + v ^ 2 := fun u v => by
    rw [add_sq, h2, zero_mul, zero_mul, add_zero]
  rw [convMul_deltaFunc_apply]
  rw [sqIdeal, Ideal.mem_span_pair] at hp
  rcases hp with ⟨a, b, rfl⟩
  have hx0 : (X 0 : PK K2) ^ 2 ∈ sqIdeal := Ideal.subset_span (by simp)
  have hx1 : (X 1 : PK K2) ^ 2 ∈ sqIdeal := Ideal.subset_span (by simp)
  have hx04 : (X 0 : PK K2) ^ 4 ∈ sqIdeal := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add]; exact Ideal.mul_mem_right _ _ hx0
  have hd0 : deltaK K2 ((X 0 : PK K2) ^ 2) =
      ((X 0 : PK K2) ^ 2) ⊗ₜ[K2] 1 + 1 ⊗ₜ[K2] ((X 0 : PK K2) ^ 2) := by
    rw [map_pow]
    simp only [deltaK, aeval_X, Matrix.cons_val_zero, hadd_sq, Algebra.TensorProduct.tmul_pow,
      one_pow]
  have hd1 : deltaK K2 ((X 1 : PK K2) ^ 2) =
      ((X 1 : PK K2) ^ 2) ⊗ₜ[K2] 1 + 1 ⊗ₜ[K2] ((X 1 : PK K2) ^ 2) +
      ((X 0 : PK K2) ^ 2) ⊗ₜ[K2] ((X 0 : PK K2) ^ 2) +
      ((X 0 : PK K2) ^ 4) ⊗ₜ[K2] ((X 0 : PK K2) ^ 4) := by
    rw [map_pow, deltaK_char2_X1, hadd_sq, hadd_sq, hadd_sq]
    simp only [Algebra.TensorProduct.tmul_pow, one_pow, ← pow_mul]
  rw [map_add, map_mul, map_mul, hd0, hd1]
  let kill : PK K2 ⊗[K2] PK K2 →ₗ[K2] K2 :=
    (TensorProduct.lid K2 K2).toLinearMap.comp
      (TensorProduct.map (lcoeff K2 (expOfFin4 i)) (lcoeff K2 (expOfFin4 j)))
  change kill _ = 0
  have hk := map_lcoeff_kill_sqIdeal i j
  have h22 : ((X 0 : PK K2) ^ 2) ⊗ₜ[K2] ((X 0 : PK K2) ^ 2) =
      ((1 : PK K2) ⊗ₜ[K2] ((X 0 : PK K2) ^ 2)) * (((X 0 : PK K2) ^ 2) ⊗ₜ[K2] 1) := by
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  have h44 : ((X 0 : PK K2) ^ 4) ⊗ₜ[K2] ((X 0 : PK K2) ^ 4) =
      ((1 : PK K2) ⊗ₜ[K2] ((X 0 : PK K2) ^ 4)) * (((X 0 : PK K2) ^ 4) ⊗ₜ[K2] 1) := by
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  rw [h22, h44]
  simp only [mul_add, map_add, ← mul_assoc]
  have k1 : kill (deltaK K2 a * (((X 0 : PK K2) ^ 2) ⊗ₜ[K2] 1)) = 0 := (hk _ _ hx0).1
  have k2 : kill (deltaK K2 a * (1 ⊗ₜ[K2] ((X 0 : PK K2) ^ 2))) = 0 := (hk _ _ hx0).2
  have k3 : kill (deltaK K2 b * (((X 1 : PK K2) ^ 2) ⊗ₜ[K2] 1)) = 0 := (hk _ _ hx1).1
  have k4 : kill (deltaK K2 b * (1 ⊗ₜ[K2] ((X 1 : PK K2) ^ 2))) = 0 := (hk _ _ hx1).2
  have k5 : kill (deltaK K2 b * (1 ⊗ₜ[K2] ((X 0 : PK K2) ^ 2)) * (((X 0 : PK K2) ^ 2) ⊗ₜ[K2] 1)) = 0 :=
    (hk _ _ hx0).1
  have k6 : kill (deltaK K2 b * (1 ⊗ₜ[K2] ((X 0 : PK K2) ^ 4)) * (((X 0 : PK K2) ^ 4) ⊗ₜ[K2] 1)) = 0 :=
    (hk _ _ hx04).1
  rw [k1, k2, k3, k4, k5, k6]
  simp

lemma convMul_dualBasis (i j : Fin 4) :
    G0.convMul (G0.pullDual 2 (dualBasis i)) (G0.pullDual 2 (dualBasis j)) =
      if h : i.val + j.val < 4 then G0.pullDual 2 (dualBasis ⟨i.val + j.val, h⟩) else 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [pullDual_dualBasis, pullDual_dualBasis]
  let rhs : Module.Dual K2 (K2 ⊗[ℤ] A0) :=
    if h : i.val + j.val < 4 then deltaFunc ⟨i.val + j.val, h⟩ else 0
  have hrhs_eq : (if h : i.val + j.val < 4 then G0.pullDual 2 (dualBasis ⟨i.val + j.val, h⟩)
      else 0) = rhs := by
    dsimp [rhs]; split_ifs with h <;> simp [pullDual_dualBasis]
  rw [hrhs_eq]
  have hrhs_kill : ∀ p ∈ sqIdeal, rhs ((baseEquiv K2).symm p) = 0 := by
    intro p hp
    dsimp [rhs]
    split_ifs with h
    · simp [deltaFunc, lcoeff_sqIdeal_eq_zero hp]
    · rfl
  have hbasis : ∀ k : Fin 4,
      G0.convMul (deltaFunc i) (deltaFunc j) ((baseEquiv K2).symm (monomial (expOfFin4 k) 1)) =
        rhs ((baseEquiv K2).symm (monomial (expOfFin4 k) 1)) := by
    intro k
    rw [convMul_deltaFunc_apply]
    have hne_exp : ∀ a b : Fin 4, a ≠ b → expOfFin4 a ≠ expOfFin4 b := by
      intro a b hab heq
      apply hab
      have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
      have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
      fin_cases a <;> fin_cases b <;> simp [expOfFin4, e0, e1] at h0 h1 ⊢
    have hl_exp : ∀ r k : Fin 4,
        lcoeff K2 (expOfFin4 r) (monomial (expOfFin4 k) (1 : K2)) = if r = k then 1 else 0 := by
      intro r k
      rw [lcoeff_apply, coeff_monomial]
      by_cases hrk : r = k
      · subst hrk; simp
      · rw [if_neg hrk, if_neg (fun h => hrk (by
          by_contra hne; exact hne_exp k r (Ne.symm hne) h))]
    have hl0 : ∀ r : Fin 4, lcoeff K2 (expOfFin4 r) (1 : PK K2) = if r = 0 then 1 else 0 :=
      fun r => hl_exp r 0
    have hlx : ∀ r : Fin 4, lcoeff K2 (expOfFin4 r) (X 0 : PK K2) = if r = 1 then 1 else 0 :=
      fun r => hl_exp r 1
    have hly : ∀ r : Fin 4, lcoeff K2 (expOfFin4 r) (X 1 : PK K2) = if r = 2 then 1 else 0 :=
      fun r => hl_exp r 2
    have hlxy : ∀ r : Fin 4,
        lcoeff K2 (expOfFin4 r) ((X 0 : PK K2) * X 1) = if r = 3 then 1 else 0 := by
      intro r
      have : (X 0 : PK K2) * X 1 = monomial (expOfFin4 3) 1 := by
        change monomial e0 1 * monomial e1 1 = monomial (e0 + e1) 1; rw [monomial_mul, one_mul]
      rw [this]; exact hl_exp r 3
    have hlx2 : ∀ r : Fin 4, lcoeff K2 (expOfFin4 r) ((X 0 : PK K2) ^ 2) = 0 :=
      fun r => lcoeff_sqIdeal_eq_zero (Ideal.subset_span (by simp)) r
    have hlx3 : ∀ r : Fin 4, lcoeff K2 (expOfFin4 r) ((X 0 : PK K2) ^ 3) = 0 :=
      fun r => lcoeff_sqIdeal_eq_zero
        (by rw [pow_succ]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))) r
    have hrhs_app : ∀ k0 : Fin 4,
        rhs ((baseEquiv K2).symm (monomial (expOfFin4 k0) 1)) =
          if i.val + j.val = k0.val then 1 else 0 := by
      intro k0
      dsimp [rhs]
      by_cases h : i.val + j.val < 4
      · rw [dif_pos h]
        change lcoeff K2 (expOfFin4 ⟨i.val + j.val, h⟩)
          (baseEquiv K2 ((baseEquiv K2).symm (monomial (expOfFin4 k0) 1))) = _
        rw [(baseEquiv K2).apply_symm_apply, hl_exp]
        simp [Fin.ext_iff]
      · rw [dif_neg h, LinearMap.zero_apply, if_neg (by have := k0.isLt; omega)]
    rw [hrhs_app k]
    fin_cases k
    · change TensorProduct.lid K2 K2
        (TensorProduct.map (lcoeff K2 (expOfFin4 i)) (lcoeff K2 (expOfFin4 j)) (deltaK K2 1)) = _
      rw [map_one]
      change lcoeff K2 (expOfFin4 i) 1 * lcoeff K2 (expOfFin4 j) 1 = _
      rw [hl0, hl0]
      fin_cases i <;> fin_cases j <;> simp
    · change TensorProduct.lid K2 K2
        (TensorProduct.map (lcoeff K2 (expOfFin4 i)) (lcoeff K2 (expOfFin4 j))
          (deltaK K2 (X 0))) = _
      have hdx : deltaK K2 (X 0) = (X 0 : PK K2) ⊗ₜ[K2] 1 + 1 ⊗ₜ[K2] (X 0 : PK K2) := by
        simp [deltaK]
      rw [hdx]
      simp only [map_add, TensorProduct.map_tmul, TensorProduct.lid_tmul, smul_eq_mul, hl0, hlx]
      fin_cases i <;> fin_cases j <;> simp
    · change TensorProduct.lid K2 K2
        (TensorProduct.map (lcoeff K2 (expOfFin4 i)) (lcoeff K2 (expOfFin4 j))
          (deltaK K2 (X 1))) = _
      rw [deltaK_char2_X1]
      simp only [map_add, TensorProduct.map_tmul, TensorProduct.lid_tmul, smul_eq_mul, hlx2,
        mul_zero, add_zero]
      simp only [hl0, hlx, hly]
      fin_cases i <;> fin_cases j <;> simp
    · have hm : monomial (expOfFin4 3) (1 : K2) = (X 0 : PK K2) * X 1 := by
        change monomial (e0 + e1) 1 = monomial e0 1 * monomial e1 1
        rw [monomial_mul, one_mul]
      change TensorProduct.lid K2 K2
        (TensorProduct.map (lcoeff K2 (expOfFin4 i)) (lcoeff K2 (expOfFin4 j))
          (deltaK K2 (monomial (expOfFin4 3) 1))) = _
      rw [hm, map_mul, deltaK_char2_X1]
      have hdx : deltaK K2 (X 0) = (X 0 : PK K2) ⊗ₜ[K2] 1 + 1 ⊗ₜ[K2] (X 0 : PK K2) := by
        simp [deltaK]
      rw [hdx]
      have hexp :
          ((X 0 : PK K2) ⊗ₜ[K2] (1 : PK K2) + 1 ⊗ₜ[K2] (X 0 : PK K2)) *
            ((X 1 : PK K2) ⊗ₜ[K2] 1 + 1 ⊗ₜ[K2] (X 1 : PK K2) +
              (X 0 : PK K2) ⊗ₜ[K2] (X 0 : PK K2) +
              ((X 0 : PK K2) ^ 2) ⊗ₜ[K2] ((X 0 : PK K2) ^ 2)) =
          ((X 0 : PK K2) * X 1) ⊗ₜ[K2] 1 + (X 0 : PK K2) ⊗ₜ[K2] (X 1 : PK K2) +
          ((X 0 : PK K2) ^ 2) ⊗ₜ[K2] (X 0 : PK K2) +
          ((X 0 : PK K2) ^ 3) ⊗ₜ[K2] ((X 0 : PK K2) ^ 2) +
          (X 1 : PK K2) ⊗ₜ[K2] (X 0 : PK K2) + 1 ⊗ₜ[K2] ((X 0 : PK K2) * X 1) +
          (X 0 : PK K2) ⊗ₜ[K2] ((X 0 : PK K2) ^ 2) +
          ((X 0 : PK K2) ^ 2) ⊗ₜ[K2] ((X 0 : PK K2) ^ 3) := by
        simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
          ← sq, one_pow, show (X 0 : PK K2) * (X 0) ^ 2 = (X 0) ^ 3 by ring]
        abel
      rw [hexp]
      simp only [map_add, TensorProduct.map_tmul, TensorProduct.lid_tmul, smul_eq_mul,
        hlx2, hlx3, zero_mul, mul_zero, add_zero]
      simp only [hl0, hlx, hly, hlxy]
      fin_cases i <;> fin_cases j <;> simp
  refine LinearMap.ext fun x => ?_
  let mkL := (Ideal.Quotient.mkₐ K2 (G0.frobIdeal 2 K2)).toLinearMap
  have hsub := coord_decomp (mkL x)
  have hmem : x - ∑ k : Fin 4, deltaFunc k x • (baseEquiv K2).symm (monomial (expOfFin4 k) 1) ∈
      G0.frobIdeal 2 K2 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change mkL _ = 0
    rw [map_sub, map_sum, sub_eq_zero]
    refine hsub.trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [map_smul]
    have hd : dualBasis k (mkL x) = deltaFunc k x := rfl
    rw [hd]; rfl
  have hp_mem := frobIdeal_le_comap_sqIdeal _ hmem
  set q := baseEquiv K2
    (x - ∑ k : Fin 4, deltaFunc k x • (baseEquiv K2).symm (monomial (expOfFin4 k) 1))
  have hxq : x = (baseEquiv K2).symm q +
      ∑ k : Fin 4, deltaFunc k x • (baseEquiv K2).symm (monomial (expOfFin4 k) 1) := by
    simp [q]
  rw [hxq, map_add, map_add, convMul_kill_sqIdeal i j hp_mem, hrhs_kill q hp_mem, zero_add,
    zero_add, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, map_smul, hbasis k]

lemma pullDual_inj {φ ψ : Module.Dual K2 (G0.FrobCoord 2 K2)}
    (h : G0.pullDual 2 φ = G0.pullDual 2 ψ) : φ = ψ := by
  refine LinearMap.ext fun z => ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact LinearMap.congr_fun h x

noncomputable def frobRepOfNilp {d : ℕ} (T : Module.End K2 (Fin d → K2)) :
    Module.Dual K2 (G0.FrobCoord 2 K2) →ₗ[K2] Module.End K2 (Fin d → K2) where
  toFun φ := ∑ j : Fin 4, φ (coordBasis j) • T ^ j.val
  map_add' φ ψ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c φ := by simp [mul_smul, Finset.smul_sum]

lemma coordBasis_dual (i j : Fin 4) :
    dualBasis i (coordBasis j) = if i = j then 1 else 0 := by
  have hd : dualBasis i (coordBasis j) =
      deltaFunc i ((baseEquiv K2).symm (monomial (expOfFin4 j) 1)) := rfl
  rw [hd]
  simp only [deltaFunc, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    AlgEquiv.apply_symm_apply]
  rw [lcoeff_apply, coeff_monomial]
  fin_cases i <;> fin_cases j <;> simp [expOfFin4, e0, e1, Finsupp.ext_iff]

lemma frobRepOfNilp_isRep {d : ℕ} (T : Module.End K2 (Fin d → K2)) (hT4 : T ^ 4 = 0) :
    IsFrobKernelRep G0 2 K2 (frobRepOfNilp T) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hT_ge : ∀ r : ℕ, 4 ≤ r → T ^ r = 0 := fun r hr => by
    rw [show r = (r - 4) + 4 by omega, pow_add, hT4, mul_zero]
  have hdb : ∀ i : Fin 4, frobRepOfNilp T (dualBasis i) = T ^ i.val := by
    intro i
    simp [frobRepOfNilp, coordBasis_dual]
  refine ⟨?_, ?_⟩
  · intro u hu
    have hu0 : u = dualBasis 0 := pullDual_inj (hu.trans dualBasis_zero_pull.symm)
    rw [hu0, hdb 0, Fin.val_zero, pow_zero]
  · intro φ ψ ω hω
    have hmul : G0.convMul (G0.pullDual 2 φ) (G0.pullDual 2 ψ) =
        G0.pullDual 2 (∑ i : Fin 4, ∑ j : Fin 4,
          (φ (coordBasis i) * ψ (coordBasis j)) •
            (if h : i.val + j.val < 4 then dualBasis ⟨i.val + j.val, h⟩ else 0)) := by
      have hcm_add_l : ∀ a b c : Module.Dual K2 (K2 ⊗[ℤ] A0),
          G0.convMul (a + b) c = G0.convMul a c + G0.convMul b c := fun a b c => by
        refine LinearMap.ext fun x => ?_
        simp [AffineGroupSchemeOverZ.convMul, TensorProduct.map_add_left]
      have hcm_add_r : ∀ a b c : Module.Dual K2 (K2 ⊗[ℤ] A0),
          G0.convMul a (b + c) = G0.convMul a b + G0.convMul a c := fun a b c => by
        refine LinearMap.ext fun x => ?_
        simp [AffineGroupSchemeOverZ.convMul, TensorProduct.map_add_right]
      have hcm_smul_l : ∀ (r : K2) (a b : Module.Dual K2 (K2 ⊗[ℤ] A0)),
          G0.convMul (r • a) b = r • G0.convMul a b := fun r a b => by
        refine LinearMap.ext fun x => ?_
        simp [AffineGroupSchemeOverZ.convMul, TensorProduct.map_smul_left]
      have hcm_smul_r : ∀ (r : K2) (a b : Module.Dual K2 (K2 ⊗[ℤ] A0)),
          G0.convMul a (r • b) = r • G0.convMul a b := fun r a b => by
        refine LinearMap.ext fun x => ?_
        simp [AffineGroupSchemeOverZ.convMul, TensorProduct.map_smul_right]
      have hcm_sum_l : ∀ (S : Finset (Fin 4)) (f : Fin 4 → Module.Dual K2 (K2 ⊗[ℤ] A0)) b,
          G0.convMul (∑ i ∈ S, f i) b = ∑ i ∈ S, G0.convMul (f i) b := fun S f b => by
        induction S using Finset.induction_on with
        | empty => refine LinearMap.ext fun x => ?_; simp [AffineGroupSchemeOverZ.convMul]
        | insert a S ha ih => rw [Finset.sum_insert ha, hcm_add_l, ih, Finset.sum_insert ha]
      have hcm_sum_r : ∀ a (S : Finset (Fin 4)) (g : Fin 4 → Module.Dual K2 (K2 ⊗[ℤ] A0)),
          G0.convMul a (∑ j ∈ S, g j) = ∑ j ∈ S, G0.convMul a (g j) := fun a S g => by
        induction S using Finset.induction_on with
        | empty => refine LinearMap.ext fun x => ?_; simp [AffineGroupSchemeOverZ.convMul]
        | insert a' S ha ih => rw [Finset.sum_insert ha, hcm_add_r, ih, Finset.sum_insert ha]
      have hpd_sum : ∀ (f : Fin 4 → Module.Dual K2 (G0.FrobCoord 2 K2)),
          G0.pullDual 2 (∑ i : Fin 4, f i) = ∑ i : Fin 4, G0.pullDual 2 (f i) :=
        fun f => LinearMap.ext fun x => by simp [AffineGroupSchemeOverZ.pullDual]
      have hpd_smul : ∀ (r : K2) (a : Module.Dual K2 (G0.FrobCoord 2 K2)),
          G0.pullDual 2 (r • a) = r • G0.pullDual 2 a :=
        fun r a => LinearMap.ext fun x => rfl
      conv_lhs => rw [dual_decomp φ, dual_decomp ψ]
      rw [hpd_sum, hpd_sum, hcm_sum_l, hpd_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hpd_smul, hcm_smul_l, hcm_sum_r, hpd_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hpd_smul, hpd_smul, hcm_smul_r, smul_smul, convMul_dualBasis]
      split_ifs <;> simp [AffineGroupSchemeOverZ.pullDual]
    have hω_eq := pullDual_inj (hω.trans hmul)
    rw [hω_eq, map_sum]
    conv_rhs => rw [dual_decomp φ, dual_decomp ψ, map_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_smul, hdb, smul_mul_smul_comm, ← pow_add]
    split_ifs with h
    · rw [hdb ⟨i.val + j.val, h⟩]
    · rw [map_zero, smul_zero, hT_ge _ (by omega), smul_zero]

lemma frobRep_eq_ofNilp {n : ℕ}
    (σ : Module.Dual K2 (G0.FrobCoord 2 K2) →ₗ[K2] Module.End K2 (Fin n → K2))
    (hσ : IsFrobKernelRep G0 2 K2 σ) :
    (σ (dualBasis 1)) ^ 4 = 0 ∧ σ = frobRepOfNilp (σ (dualBasis 1)) := by
  rcases hσ with ⟨h1, hmul⟩
  have hd0 : σ (dualBasis 0) = 1 := h1 (dualBasis 0) dualBasis_zero_pull
  have hd2 : σ (dualBasis 2) = σ (dualBasis 1) ^ 2 := by
    rw [sq]; exact hmul (dualBasis 1) (dualBasis 1) (dualBasis 2) (by
      simpa using (convMul_dualBasis 1 1).symm)
  have hd3 : σ (dualBasis 3) = σ (dualBasis 1) ^ 3 := by
    rw [pow_succ', ← hd2]; exact hmul (dualBasis 1) (dualBasis 2) (dualBasis 3) (by
      simpa using (convMul_dualBasis 1 2).symm)
  have hd4 : σ (dualBasis 1) ^ 4 = 0 := by
    rw [pow_succ', ← hd3]
    have h0 := hmul (dualBasis 1) (dualBasis 3) 0 (by
      simpa [AffineGroupSchemeOverZ.pullDual] using (convMul_dualBasis 1 3).symm)
    rwa [map_zero, eq_comm] at h0
  refine ⟨hd4, LinearMap.ext fun φ => ?_⟩
  conv_lhs => rw [dual_decomp φ]
  simp only [map_sum, map_smul, frobRepOfNilp, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun j _ => ?_
  fin_cases j <;> simp [hd0, hd2, hd3]

theorem isFiniteFrobRepType_G0 :
    @IsFiniteFrobRepType A0 _ G0 2 ⟨Nat.prime_two⟩ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨4, fun i => i.val + 1, fun i => frobRepOfNilp (jordanEnd (i.val + 1)),
    fun i => frobRepOfNilp_isRep _ (jordanEnd_pow_four i), ?_⟩
  intro n σ hσ ⟨hnt, hind⟩
  obtain ⟨hT4, hσ_eq⟩ := frobRep_eq_ofNilp σ hσ
  have hindT : ∀ P Q : Submodule K2 (Fin n → K2),
      P.map (σ (dualBasis 1)) ≤ P → Q.map (σ (dualBasis 1)) ≤ Q → IsCompl P Q →
      P = ⊥ ∨ Q = ⊥ := by
    intro P Q hP hQ hPQ
    exact hind P Q (fun φ => by
      have hpow : ∀ r : ℕ, P.map (σ (dualBasis 1) ^ r) ≤ P := fun r => by
        induction r with
        | zero => rintro _ ⟨x, hx, rfl⟩; exact hx
        | succ r ihr =>
          rintro _ ⟨x, hx, rfl⟩
          rw [pow_succ', Module.End.mul_apply]
          exact hP (Submodule.mem_map_of_mem (ihr (Submodule.mem_map_of_mem hx)))
      rintro _ ⟨x, hx, rfl⟩
      rw [hσ_eq]
      change (∑ j : Fin 4, φ (coordBasis j) • (σ (dualBasis 1) ^ j.val) x) ∈ P
      exact Submodule.sum_mem P fun j _ =>
        Submodule.smul_mem P _ (hpow j.val (Submodule.mem_map_of_mem hx)))
      (fun φ => by
        have hpow : ∀ r : ℕ, Q.map (σ (dualBasis 1) ^ r) ≤ Q := fun r => by
          induction r with
          | zero => rintro _ ⟨x, hx, rfl⟩; exact hx
          | succ r ihr =>
            rintro _ ⟨x, hx, rfl⟩
            rw [pow_succ', Module.End.mul_apply]
            exact hQ (Submodule.mem_map_of_mem (ihr (Submodule.mem_map_of_mem hx)))
        rintro _ ⟨x, hx, rfl⟩
        rw [hσ_eq]
        change (∑ j : Fin 4, φ (coordBasis j) • (σ (dualBasis 1) ^ j.val) x) ∈ Q
        exact Submodule.sum_mem Q fun j _ =>
          Submodule.smul_mem Q _ (hpow j.val (Submodule.mem_map_of_mem hx)))
      hPQ
  obtain ⟨i, e, he⟩ := nilpotent_four_indecomp_iso_jordan (σ (dualBasis 1)) hT4 hnt hindT
  have he_pow : ∀ (r : ℕ) (v : Fin n → K2),
      e ((σ (dualBasis 1) ^ r) v) = (jordanEnd (i.val + 1) ^ r) (e v) := by
    intro r
    induction r with
    | zero => intro v; rfl
    | succ r ihr =>
      intro v
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, he, ihr]
  refine ⟨i, e, fun φ v => ?_⟩
  conv_lhs => rw [hσ_eq]
  simp only [frobRepOfNilp, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply,
    LinearMap.smul_apply, map_sum, map_smul, he_pow]

end FrobKernelG0

end DisproofMo497842

open DisproofMo497842 OMA.S_mo_497842 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_497842.main) := by
  intro hmain
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have heq := hmain 2 A0 G0 G0_isSmoothUnipotent 2
  have hrhs : frobKernelRepType G0 2 = RepType.finite := by
    simp [frobKernelRepType, isFiniteFrobRepType_G0]
  have hlhs : pointsRepType G0 (ZMod 2) ≠ RepType.finite := by
    unfold pointsRepType
    rw [if_neg not_isFinitePointRepType_G0]
    split_ifs <;> rintro ⟨⟩
  exact hlhs (heq.trans hrhs)
