import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-!
MathOverflow 71791: Local freeness of direct images.
https://mathoverflow.net/questions/71791

Over a discrete valuation ring `R`, a rank-`r` locally free sheaf (vector bundle) on
`ℙ¹_R = Spec R[T] ∪ Spec R[T⁻¹]` trivialized on the standard affine open cover is given
by a transition matrix `g ∈ GL_r(R[T, T⁻¹])`, with dual vector bundle having transition
matrix `(g⁻¹)ᵀ`. Its Čech complex on the standard affine cover computes the direct images
`R⁰ f_* F = H⁰(ℙ¹_R, F)` and `R¹ f_* F = H¹(ℙ¹_R, F)` (while `R^q f_* F = 0` for `q ≥ 2`).

We state the existence of a counterexample (due to Jason Starr): for every discrete
valuation ring `R`, there is a locally free sheaf `F` on `ℙ¹_R` whose direct images
`H⁰(ℙ¹_R, F)` and `H¹(ℙ¹_R, F)` are free `R`-modules, yet `H¹(ℙ¹_R, F^∨)` is not free.
-/

namespace OMA.S_mo_71791

noncomputable section

/-- Sections of `O_{ℙ¹_R}` on the affine chart `U₀ = D₊(X₀) = Spec R[T]`. -/
def posSubmodule (R : Type*) [CommRing R] : Submodule R (LaurentPolynomial R) where
  carrier := { f | ∀ n : ℤ, n < 0 → f.coeff n = 0 }
  add_mem' {f g} hf hg n hn := by
    simp [hf n hn, hg n hn]
  zero_mem' n _ := by simp
  smul_mem' r {f} hf n hn := by
    simp [hf n hn]

/-- Sections of `O_{ℙ¹_R}` on the affine chart `U₁ = D₊(X₁) = Spec R[T⁻¹]`. -/
def negSubmodule (R : Type*) [CommRing R] : Submodule R (LaurentPolynomial R) where
  carrier := { f | ∀ n : ℤ, 0 < n → f.coeff n = 0 }
  add_mem' {f g} hf hg n hn := by
    simp [hf n hn, hg n hn]
  zero_mem' n _ := by simp
  smul_mem' r {f} hf n hn := by
    simp [hf n hn]

/-- Transition matrix `(g⁻¹)ᵀ` of the dual vector bundle `F^∨` on `ℙ¹_R`. -/
def dualTransition {R : Type*} [CommRing R] {r : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin r) (LaurentPolynomial R)) :
    Matrix.GeneralLinearGroup (Fin r) (LaurentPolynomial R) where
  val := g⁻¹.val.transpose
  inv := g.val.transpose
  val_inv := by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
  inv_val := by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]

/-- Čech differential `F(U₀) × F(U₁) → F(U₀ ∩ U₁)` on the standard affine open cover of `ℙ¹_R`. -/
def cechMap (R : Type*) [CommRing R] {r : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin r) (LaurentPolynomial R)) :
    ((Fin r → posSubmodule R) × (Fin r → negSubmodule R)) →ₗ[R]
      (Fin r → LaurentPolynomial R) where
  toFun v := (fun i => (v.1 i).1) - g.val.mulVec (fun i => (v.2 i).1)
  map_add' v w := by
    funext i
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Submodule.coe_add, Pi.sub_apply]
    have hmul : g.val.mulVec (fun j => (v.2 j).1 + (w.2 j).1) i =
        g.val.mulVec (fun j => (v.2 j).1) i + g.val.mulVec (fun j => (w.2 j).1) i := by
      have := congr_fun (Matrix.mulVec_add g.val (fun j => (v.2 j).1) (fun j => (w.2 j).1)) i
      exact this
    rw [hmul]
    abel
  map_smul' c v := by
    funext i
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Submodule.coe_smul_of_tower,
      RingHom.id_apply, Pi.sub_apply, Matrix.mulVec, dotProduct]
    simp only [LaurentPolynomial.smul_eq_C_mul]
    rw [mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

/-- The 0th direct image `R⁰ f_* F = H⁰(ℙ¹_R, F)` as an `R`-module. -/
abbrev H0 (R : Type*) [CommRing R] {r : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin r) (LaurentPolynomial R)) : Type _ :=
  LinearMap.ker (cechMap R g)

/-- The 1st direct image `R¹ f_* F = H¹(ℙ¹_R, F)` as an `R`-module. -/
abbrev H1 (R : Type*) [CommRing R] {r : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin r) (LaurentPolynomial R)) : Type _ :=
  (Fin r → LaurentPolynomial R) ⧸ LinearMap.range (cechMap R g)

end

/-- For every discrete valuation ring `R`, there exists a locally free sheaf `F` on `ℙ¹_R`
(specified by its transition matrix `g ∈ GL_r(R[T, T⁻¹])` on the standard affine cover)
such that all direct images `H⁰(ℙ¹_R, F)` and `H¹(ℙ¹_R, F)` are free `R`-modules,
whereas `H¹(ℙ¹_R, F^∨)` for the dual sheaf `F^∨` is not a free `R`-module. -/
theorem main :
    ∀ (R : Type) [CommRing R] [IsDomain R], IsDiscreteValuationRing R →
      ∃ (r : ℕ) (g : Matrix.GeneralLinearGroup (Fin r) (LaurentPolynomial R)),
        Module.Free R (H0 R g) ∧
        Module.Free R (H1 R g) ∧
        ¬ Module.Free R (H1 R (dualTransition g)) := by
  sorry

end OMA.S_mo_71791
