import Mathlib

/-!
# Opposite semistability and closed orbits in affine GIT

Source: https://mathoverflow.net/questions/253081
Credit: @kent234535

The last paragraph asks whether simultaneous semistability for a character and its inverse
forces the orbit to be closed. We write a semi-invariant in the point-action convention
\(f(gp)=\chi(g)^n f(p)\). The inverse convention exchanges the two conditions.
This statement tests that implication on the split complex
two-torus acting on affine four-space with the two pairs of opposite weights.
-/

namespace OMA.S_mo_253081

noncomputable section

abbrev Affine4 := Fin 4 → ℂ
abbrev Torus := ℂˣ × ℂˣ
abbrev CoordinateRing := MvPolynomial (Fin 4) ℂ

/-- The standard closed affine realization of the split two-torus. -/
def TorusPoints : Set Affine4 := {z | z 0 * z 1 = 1 ∧ z 2 * z 3 = 1}

def torusCoords (g : Torus) : Affine4 :=
  ![(g.1 : ℂ), ((g.1⁻¹ : ℂˣ) : ℂ), (g.2 : ℂ), ((g.2⁻¹ : ℂˣ) : ℂ)]

def act (g : Torus) (p : Affine4) : Affine4 := fun i => torusCoords g i * p i

def character : Torus →* ℂˣ := MonoidHom.fst _ _

def oppositeCharacter : Torus →* ℂˣ where
  toFun g := (character g)⁻¹
  map_one' := by simp
  map_mul' := by simp [mul_comm]

def Semistable (χ : Torus →* ℂˣ) (p : Affine4) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ f : CoordinateRing,
    MvPolynomial.eval p f ≠ 0 ∧
      ∀ (g : Torus) (q : Affine4),
        MvPolynomial.eval (act g q) f = ((χ g : ℂ) ^ n) * MvPolynomial.eval q f

def ClosedOrbit (p : Affine4) : Prop :=
  ∃ I : Ideal CoordinateRing, Set.range (fun g : Torus => act g p) = MvPolynomial.zeroLocus ℂ I

theorem main :
    ∀ p : Affine4, Semistable character p → Semistable oppositeCharacter p → ClosedOrbit p := by
  sorry

end

end OMA.S_mo_253081
