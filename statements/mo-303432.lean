import Mathlib

/-!
Source: https://mathoverflow.net/questions/303432/dimension-of-linear-complex-symplectic-reduction
Credit: @kent234535

主问的反例是 SL₄ 作用在 4×4 矩阵空间的余切空间。两个闭点位于同一仿射辛约化，
其光滑邻域分别为 Gₘ × A¹ 和 GL₂ × GL₂。坐标环取动量零纤维的概形坐标环。
invariants 对所有复代数的点检验代数群作用下的不变性。ChartPointOfDimension
用主开集的光滑性、复值闭点与极大理想的高度表述原题中的光滑点局部维数。
-/

noncomputable section

namespace OMA.S_mo_303432

open Matrix

variable {R : Type*} [CommRing R]

def skForm {ι : Type*} [Fintype ι] (A B A' B' : Matrix ι ι R) : R :=
  (A * B' - A' * B).trace


inductive Coordinate
  | a (i j : Fin 4)
  | b (i j : Fin 4)
  | scalar

abbrev Polynomials := MvPolynomial Coordinate ℂ

def genericA : Matrix (Fin 4) (Fin 4) Polynomials :=
  fun i j => MvPolynomial.X (.a i j)

def genericB : Matrix (Fin 4) (Fin 4) Polynomials :=
  fun i j => MvPolynomial.X (.b i j)

def momentEquation : Matrix (Fin 4) (Fin 4) Polynomials :=
  genericA * genericB - (MvPolynomial.X Coordinate.scalar : Polynomials) • 1

def momentIdeal : Ideal Polynomials :=
  Ideal.span (Set.range fun ij : Fin 4 × Fin 4 => momentEquation ij.1 ij.2)

abbrev MomentRing := Polynomials ⧸ momentIdeal

abbrev takeClass : Polynomials →ₐ[ℂ] MomentRing :=
  Ideal.Quotient.mkₐ ℂ momentIdeal

structure MomentPoint (R : Type*) [CommRing R] where
  A : Matrix (Fin 4) (Fin 4) R
  B : Matrix (Fin 4) (Fin 4) R
  lam0 : R
  equation : A * B = lam0 • 1

def val (p : MomentPoint R) : Coordinate → R
  | .a i j => p.A i j
  | .b i j => p.B i j
  | .scalar => p.lam0

def evaluate [Algebra ℂ R] (p : MomentPoint R) : MomentRing →ₐ[ℂ] R := by
  let f : Polynomials →ₐ[ℂ] R := MvPolynomial.aeval (val p)
  have hA : genericA.map f = p.A := by
    ext i j
    simp [genericA, f, val]
  have hB : genericB.map f = p.B := by
    ext i j
    simp [genericB, f, val]
  have hScalar : ((MvPolynomial.X Coordinate.scalar : Polynomials) • (1 : Matrix (Fin 4) (Fin 4) Polynomials)).map f =
      p.lam0 • (1 : Matrix (Fin 4) (Fin 4) R) := by
    ext i j
    by_cases h : i = j <;> simp [f, val, h]
  have hE : momentEquation.map f = 0 := by
    rw [momentEquation, Matrix.map_sub f (map_sub f), Matrix.map_mul, hA, hB,
      hScalar, p.equation, sub_self]
  refine Ideal.Quotient.liftₐ momentIdeal f ?_
  have hker : momentIdeal ≤ RingHom.ker f.toRingHom := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact congrFun (congrFun hE i) j
  exact fun x hx => RingHom.mem_ker.mp (hker hx)


def MomentPoint.act (p : MomentPoint R) (g : Matrix.SpecialLinearGroup (Fin 4) R) :
    MomentPoint R where
  A := (g : Matrix (Fin 4) (Fin 4) R) * p.A
  B := p.B * (↑g⁻¹ : Matrix (Fin 4) (Fin 4) R)
  lam0 := p.lam0
  equation := by
    rw [mul_assoc, ← mul_assoc p.A p.B, p.equation, Matrix.smul_mul, one_mul,
      Matrix.mul_smul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel]
    rfl

def invariants : Subalgebra ℂ MomentRing where
  carrier := {f | ∀ (S : Type) [CommRing S] [Algebra ℂ S]
    (p : MomentPoint S) (g : Matrix.SpecialLinearGroup (Fin 4) S),
      evaluate (p.act g) f = evaluate p f}
  algebraMap_mem' c S _ _ p g := by simp
  add_mem' f₁ f₂ S _ _ p g := by simp only [map_add]; exact congrArg₂ (· + ·) (f₁ S p g) (f₂ S p g)
  mul_mem' f₁ f₂ S _ _ p g := by simp only [map_mul]; exact congrArg₂ (· * ·) (f₁ S p g) (f₂ S p g)
  zero_mem' _ _ _ _ _ := by simp
  one_mem' _ _ _ _ _ := by simp


def ChartPointOfDimension (s : invariants) (n : ℕ) : Prop :=
  ∃ e : Localization.Away s →ₐ[ℂ] ℂ,
    Algebra.Smooth ℂ (Localization.Away s) ∧
    let p := RingHom.ker (e.toRingHom.comp (algebraMap invariants (Localization.Away s)))
    p.IsMaximal ∧ p.height = (n : ℕ∞)


abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℂ
abbrev SL4 := Matrix.SpecialLinearGroup (Fin 4) ℂ
abbrev V := Mat4 × Mat4

def cotangentAction (g : SL4) : V →ₗ[ℂ] V where
  toFun v := ((g : Mat4) * v.1, v.2 * (↑g⁻¹ : Mat4))
  map_add' v w := by
    change ((g : Mat4) * (v.1+w.1), (v.2+w.2) * (↑g⁻¹ : Mat4)) = _
    rw [Matrix.mul_add, Matrix.add_mul]
    rfl
  map_smul' c v := by
    change ((g : Mat4) * (c • v.1), (c • v.2) * (↑g⁻¹ : Mat4)) = _
    rw [Matrix.mul_smul, Matrix.smul_mul]
    rfl

def cotangentRepresentation : SL4 →* Module.End ℂ V where
  toFun := cotangentAction
  map_one' := by
    apply LinearMap.ext
    intro v
    simp [cotangentAction, Module.End.one_apply]
  map_mul' g h := by
    apply LinearMap.ext
    intro v
    simp only [cotangentAction, Module.End.mul_apply, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.SpecialLinearGroup.coe_mul, _root_.mul_inv_rev]
    simp [Matrix.mul_assoc]

def omega : LinearMap.BilinForm ℂ V where
  toFun v :=
    { toFun := fun w => skForm v.1 v.2 w.1 w.2
      map_add' := fun w u => by
        simp only [skForm, Prod.fst_add, Prod.snd_add, Matrix.mul_add, Matrix.add_mul,
          Matrix.trace_sub, Matrix.trace_add]
        abel
      map_smul' := fun c w => by
        simp [skForm, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul,
          smul_sub, mul_sub] }
  map_add' v w := by
    apply LinearMap.ext
    intro u
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, skForm, Prod.fst_add,
      Prod.snd_add, Matrix.mul_add, Matrix.add_mul, Matrix.trace_sub, Matrix.trace_add]
    abel
  map_smul' c v := by
    apply LinearMap.ext
    intro u
    simp [skForm, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul, smul_sub, mul_sub]


theorem main :
    (∀ H : Subgroup SL4, H.Normal →
      (∀ g ∈ H, IsNilpotent ((g : Mat4) - 1)) → H = ⊥) ∧
    (∀ v : V, omega v v = 0) ∧
    (∀ v : V, (∀ w, omega v w = 0) → v = 0) ∧
    (∀ (g : SL4) (v w : V),
      omega (cotangentRepresentation g v) (cotangentRepresentation g w) = omega v w) ∧
    (∀ (A B : Mat4),
      (∀ X : Mat4, X.trace = 0 →
        (1 / 2 : ℂ) * omega (X * A, -(B * X)) (A, B) = 0) ↔
        ∃ lam : ℂ, A * B = lam • (1 : Mat4)) ∧
    (∃ s t : invariants, ChartPointOfDimension s 2 ∧ ChartPointOfDimension t 8) := by
  sorry

end OMA.S_mo_303432

end
