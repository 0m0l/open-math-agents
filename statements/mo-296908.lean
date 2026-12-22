import Mathlib

noncomputable section

namespace OMA.S_mo_296908

open Matrix Set
open scoped Matrix

abbrev M := Matrix (Fin 2) (Fin 2) ℂ
abbrev G := Matrix.GeneralLinearGroup (Fin 2) ℂ

/-- The space of binary symmetric forms, in matrix coordinates. -/
def forms : Submodule ℂ M where
  carrier := {A | A.transpose = A}
  zero_mem' := by simp
  add_mem' := by
    intro A B hA hB
    change (A + B).transpose = A + B
    rw [transpose_add, show A.transpose = A from hA, show B.transpose = B from hB]
  smul_mem' := by
    intro c A hA
    change (c • A).transpose = c • A
    rw [transpose_smul, show A.transpose = A from hA]

/-- The linear congruence representation of the full general linear group. -/
def rho : G →* Module.End ℂ forms where
  toFun g :=
    { toFun := fun A => ⟨(g : M) * (A : M) * (g : M).transpose, by
        change ((g : M) * (A : M) * (g : M).transpose).transpose = _
        simp only [transpose_mul, transpose_transpose, show (A : M).transpose = A from A.2,
          mul_assoc]⟩
      map_add' := by
        intro A B
        apply Subtype.ext
        change (g : M) * ((A : M) + (B : M)) * (g : M).transpose = _
        simp [mul_add, add_mul]
      map_smul' := by
        intro c A
        apply Subtype.ext
        change (g : M) * (c • (A : M)) * (g : M).transpose = _
        simp }
  map_one' := by
    ext A : 1
    apply Subtype.ext
    change (1 : M) * (A : M) * (1 : M).transpose = A
    simp
  map_mul' g h := by
    ext A : 1
    apply Subtype.ext
    change ((g : M) * (h : M)) * (A : M) * ((g : M) * (h : M)).transpose =
      (g : M) * ((h : M) * (A : M) * (h : M).transpose) * (g : M).transpose
    simp [transpose_mul, mul_assoc]

def J : M := !![0, 1; 1, 0]

def splitForm : forms := ⟨J, by
  change J.transpose = J
  ext i j
  fin_cases i <;> fin_cases j <;> rfl⟩

def diagU (a b : ℂˣ) : G :=
  ⟨diagonal ![(a : ℂ), (b : ℂ)], diagonal ![(↑a⁻¹ : ℂ), (↑b⁻¹ : ℂ)], by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, diagonal_apply],
    by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, diagonal_apply]⟩

/-- The split one-dimensional torus, with inverse coordinate on the second axis. -/
def D : ℂˣ →* G where
  toFun a := diagU a a⁻¹
  map_one' := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagU]
  map_mul' a b := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diagU, Matrix.mul_apply, diagonal_apply, mul_comm]

def Z : Subgroup G := D.range

abbrev Coords := Fin 2 × Fin 2

def principal (p : MvPolynomial Coords ℂ) : Set M :=
  {A | MvPolynomial.eval (fun ij => A ij.1 ij.2) p ≠ 0}

/-- The Zariski topology on the affine space of matrices. -/
abbrev zariski : TopologicalSpace M :=
  TopologicalSpace.generateFrom (Set.range principal)

def stabilizerMatrices : Set M := {A | A * J * A.transpose = J}

/-- In dimension two, unipotence is equivalent to characteristic polynomial
    `(X - 1)^2`. We use the trace and determinant coefficients of that polynomial. -/
def Unipotent2 (A : M) : Prop := A 0 0 + A 1 1 = 2 ∧ A.det = 1

/-- The absence of a nontrivial normal subgroup of unipotent matrices. This is
    stronger than the vanishing of the connected algebraic unipotent radical. -/
def NoNormalUnipotents (H : Subgroup G) : Prop :=
  ∀ N : Subgroup G, N ≤ H →
    (∀ h ∈ H, ∀ n ∈ N, h * n * h⁻¹ ∈ N) →
    (∀ n ∈ N, Unipotent2 (n : M)) → N = ⊥

/-- The action on binary symmetric forms has the Zariski-open orbit of
    nonsingular forms. The identity component of the stabilizer of the split
    form is the displayed torus. Both groups have trivial unipotent radical,
    but the induced map of abelianizations has infinite kernel. -/
theorem main :
    Set.range (fun g : G => rho g splitForm) =
      {A : forms | (A : M).det ≠ 0} ∧
    @IsOpen forms (TopologicalSpace.induced (fun A : forms => (A : M)) zariski)
      (Set.range (fun g : G => rho g splitForm)) ∧
    (∀ (A : forms) (i j : Fin 2), ∃ p : MvPolynomial Coords ℂ, ∀ g : G,
      MvPolynomial.eval (fun ij => (g : M) ij.1 ij.2) p =
        (rho g A : M) i j) ∧
    stabilizerMatrices =
      (fun g : G => (g : M)) '' {g | rho g splitForm = splitForm} ∧
    @connectedComponentIn M zariski stabilizerMatrices (1 : M) =
      Set.range (fun a : ℂˣ => (D a : M)) ∧
    Function.Injective D ∧
    NoNormalUnipotents (⊤ : Subgroup G) ∧ NoNormalUnipotents Z ∧
    Infinite (Abelianization.map Z.subtype).ker := by
  sorry

end OMA.S_mo_296908
