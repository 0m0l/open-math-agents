import Mathlib

/-!
# Classification of complex vs. mod-p smooth representations of p-adic reductive groups

Source: https://mathoverflow.net/questions/300686
Reference: Abe–Henniart–Herzig–Vignéras, "A classification of irreducible admissible mod p
representations of p-adic reductive groups", arXiv:1412.0737.

Question:
In Theorems 1–3 of arXiv:1412.0737, irreducible admissible mod-p representations of a p-adic
reductive group G(F) are classified via parabolic induction from supersingular representations of
Levi subgroups. In particular, for G = GL_2(ℚ_p) and its upper-triangular Borel subgroup B, the
mod-p smooth parabolic induction Ind_B^G(χ₁ ⊗ χ₂) is irreducible for every pair of distinct smooth
characters χ₁ ≠ χ₂ of ℚ_pˣ. Does the same classification statement hold for complex smooth
representations?
-/

namespace OMA.S_mo_300686

/-- The group `GL₂(ℚ_p)` of invertible `2 × 2` matrices over the p-adic numbers. -/
abbrev GL2Qp (p : ℕ) [Fact p.Prime] := Matrix.GeneralLinearGroup (Fin 2) ℚ_[p]

/-- An upper-triangular Borel matrix `![![a, u], ![0, d]]` in `GL₂(ℚ_p)`. -/
noncomputable def borelMat (p : ℕ) [Fact p.Prime] (a d : ℚ_[p]ˣ) (u : ℚ_[p]) : GL2Qp p where
  val := !![(a : ℚ_[p]), u; 0, (d : ℚ_[p])]
  inv := !![(a⁻¹ : ℚ_[p]), -((a⁻¹ : ℚ_[p]) * u * (d⁻¹ : ℚ_[p])); 0, (d⁻¹ : ℚ_[p])]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    calc
      -((a : ℚ_[p]) * ((a⁻¹ : ℚ_[p]) * u * (d⁻¹ : ℚ_[p]))) + u * (d⁻¹ : ℚ_[p])
          = -(((a : ℚ_[p]) * (a⁻¹ : ℚ_[p])) * u * (d⁻¹ : ℚ_[p])) + u * (d⁻¹ : ℚ_[p]) := by ring
      _ = 0 := by simp
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- A smooth complex character of `ℚ_pˣ`: a group homomorphism `ℚ_pˣ →* ℂˣ` with open kernel. -/
structure SmoothChar (p : ℕ) [Fact p.Prime] where
  toFun : ℚ_[p]ˣ →* ℂˣ
  isOpen_ker : IsOpen (toFun.ker : Set ℚ_[p]ˣ)

/-- Smooth parabolic induction `Ind_B^{GL₂(ℚ_p)}(χ₁ ⊗ χ₂)` as a `ℂ`-subspace of functions
`GL₂(ℚ_p) → ℂ`: functions right-invariant under some open subgroup of `GL₂(ℚ_p)` and transforming
on the left under the upper-triangular Borel subgroup by `χ₁ ⊗ χ₂`. -/
def ParabolicInd (p : ℕ) [Fact p.Prime] (χ₁ χ₂ : SmoothChar p) :
    Submodule ℂ (GL2Qp p → ℂ) where
  carrier :=
    { f | (∀ (a d : ℚ_[p]ˣ) (u : ℚ_[p]) (g : GL2Qp p),
            f (borelMat p a d u * g) = (χ₁.toFun a : ℂ) * (χ₂.toFun d : ℂ) * f g) ∧
          (∃ U : Subgroup (GL2Qp p), IsOpen (U : Set (GL2Qp p)) ∧
            ∀ g u, u ∈ U → f (g * u) = f g) }
  add_mem' := by
    rintro f₁ f₂ ⟨hf₁, U₁, hU₁o, hU₁⟩ ⟨hf₂, U₂, hU₂o, hU₂⟩
    refine ⟨fun a d u g => ?_, U₁ ⊓ U₂, hU₁o.inter hU₂o, fun g u hu => ?_⟩
    · simp [Pi.add_apply, hf₁, hf₂, mul_add]
    · simp [Pi.add_apply, hU₁ g u hu.1, hU₂ g u hu.2]
  zero_mem' := by
    refine ⟨fun a d u g => by simp, ⊤, isOpen_univ, fun _ _ _ => rfl⟩
  smul_mem' := by
    rintro c f ⟨hf, U, hUo, hU⟩
    refine ⟨fun a d u g => ?_, U, hUo, fun g u hu => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, hf]
      ring
    · simp [Pi.smul_apply, hU g u hu]

/-- Right-translation invariance of a `ℂ`-subspace of `GL₂(ℚ_p) → ℂ`. -/
def IsGInvariant (p : ℕ) [Fact p.Prime] (W : Submodule ℂ (GL2Qp p → ℂ)) : Prop :=
  ∀ g : GL2Qp p, ∀ f ∈ W, (fun x => f (x * g)) ∈ W

/-- Irreducibility of the smooth parabolic induction `Ind_B^{GL₂(ℚ_p)}(χ₁ ⊗ χ₂)` under right
translation by `GL₂(ℚ_p)`. -/
def IsIrreducibleInd (p : ℕ) [Fact p.Prime] (χ₁ χ₂ : SmoothChar p) : Prop :=
  ParabolicInd p χ₁ χ₂ ≠ ⊥ ∧
    ∀ W : Submodule ℂ (GL2Qp p → ℂ),
      W ≤ ParabolicInd p χ₁ χ₂ → IsGInvariant p W →
      W = ⊥ ∨ W = ParabolicInd p χ₁ χ₂

/-- Conjectured extension of the mod-p classification (arXiv:1412.0737, Theorems 1–3) to complex
representations: for every prime `p` and every pair of distinct smooth complex characters
`χ₁ ≠ χ₂` of `ℚ_pˣ`, the smooth parabolic induction `Ind_B^{GL₂(ℚ_p)}(χ₁ ⊗ χ₂)` is irreducible. -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (χ₁ χ₂ : SmoothChar p),
      χ₁ ≠ χ₂ → IsIrreducibleInd p χ₁ χ₂ := by
  sorry

end OMA.S_mo_300686
