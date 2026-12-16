import Mathlib

/-!
Source: https://mathoverflow.net/questions/56242

Iwaniec §12.5 and the question assert that the Atkin–Lehner–Li classes modulo
`Γ₀(D)` act by slash on modular forms of weight `k` and character `χ_D`.
Their simultaneous eigenspace with signs `δ_p` consists exactly of the forms
whose Fourier coefficient at `n` vanishes whenever some local character
`(P/n)` is `-δ_p`, where `P` is the prime discriminant at `p`.
Since the assertion is about classes modulo `Γ₀(D)`, the matrix
representatives in (12.70) can be chosen arbitrarily. We use the usual
determinant-normalized slash and formalize the eigenspace equality.
-/

namespace OMA.S_mo_56242

open Matrix UpperHalfPlane
open scoped MatrixGroups ModularForm Manifold

/-- An odd prime discriminant or one of the three prime discriminants at 2. -/
def PrimeDiscriminant (P : ℤ) : Prop :=
  P = -4 ∨ P = 8 ∨ P = -8 ∨ (P.natAbs.Prime ∧ P % 4 = 1)

/-- The local Kronecker character of a prime discriminant. -/
def localChar (P n : ℤ) : ℤ :=
  if P = -4 then if n % 2 = 0 then 0 else if n % 4 = 1 then 1 else -1
  else if P = 8 then
    if n % 2 = 0 then 0 else if n % 8 = 1 ∨ n % 8 = 7 then 1 else -1
  else if P = -8 then
    if n % 2 = 0 then 0 else if n % 8 = 1 ∨ n % 8 = 3 then 1 else -1
  else jacobiSym n P.natAbs

def character (ps : Finset ℤ) (n : ℤ) : ℤ := ∏ P ∈ ps, localChar P n

/-- The prime discriminant factorization of a positive quadratic discriminant. -/
def Factorization (ps : Finset ℤ) (D : ℕ) : Prop :=
  1 < D ∧ (∏ P ∈ ps, P) = (D : ℤ) ∧
  (∀ P ∈ ps, PrimeDiscriminant P) ∧
  (∀ P ∈ ps, ∀ Q ∈ ps, P ≠ Q → P.natAbs.Coprime Q.natAbs)

/-- A modular form with the given quadratic nebentypus, using the rational cusps. -/
def IsForm (D : ℕ) (ps : Finset ℤ) (k : ℤ) (f : ℍ → ℂ) : Prop :=
  MDiff f ∧
  (∀ c : OnePoint ℝ, IsCusp c 𝒮ℒ → c.IsBoundedAt f k) ∧
  (∀ γ : SL(2, ℤ), γ ∈ CongruenceSubgroup.Gamma0 D →
    f ∣[k] γ = (character ps (γ.val 1 1) : ℂ) • f)

noncomputable def realGL : GL (Fin 2) ℚ →* GL (Fin 2) ℝ :=
  GeneralLinearGroup.map (Rat.castHom ℝ)

/-- Integer matrix representatives of the exact-divisor Atkin–Lehner class. -/
def IsRepresentative (D M : ℕ) (g : GL (Fin 2) ℚ) : Prop :=
  ∃ A : Matrix (Fin 2) (Fin 2) ℤ,
    (g : Matrix (Fin 2) (Fin 2) ℚ) = A.map (Int.castRingHom ℚ) ∧
    A.det = (M : ℤ) ∧ (M : ℤ) ∣ A 0 0 ∧ (M : ℤ) ∣ A 1 1 ∧ (D : ℤ) ∣ A 1 0

/-- The standard determinant-normalized weight slash on these representatives. -/
noncomputable def atkinSlash (k : ℤ) (M : ℕ) (g : GL (Fin 2) ℚ) (f : ℍ → ℂ) : ℍ → ℂ :=
  (↑(Real.sqrt (M : ℝ)) : ℂ) ^ (2 - k) • (f ∣[k] realGL g)

theorem main :
    ∀ (D : ℕ) (ps : Finset ℤ), Factorization ps D →
    ∀ (k : ℤ) (g : ℤ → GL (Fin 2) ℚ),
      (∀ P ∈ ps, IsRepresentative D P.natAbs (g P)) →
    ∀ (δ : ℤ → ℤ), (∀ P ∈ ps, δ P = 1 ∨ δ P = -1) →
    ∀ (f : ℍ → ℂ), IsForm D ps k f →
      ((∀ P ∈ ps, atkinSlash k P.natAbs (g P) f = (δ P : ℂ) • f) ↔
      (∀ P ∈ ps, ∀ n : ℕ, localChar P n = -δ P →
        (UpperHalfPlane.qExpansion 1 f).coeff n = 0)) := by
  sorry

end OMA.S_mo_56242
