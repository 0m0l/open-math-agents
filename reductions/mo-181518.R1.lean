import OMAStatements.S_mo_181518

namespace OMA.R_mo_181518_R1

def H1 : Prop :=
  (∀ a b : ℕ, 1 ≤ a → 2 ≤ b →
    ∀ P : MvPolynomial (Fin (b * a + 1)) ℂ, P.IsHomogeneous b →
      MvPolynomial.aeval (fun i : Fin (b * a + 1) =>
        ((∑ j : Fin (b + 1), Polynomial.C (MvPolynomial.X j : MvPolynomial (Fin (b + 1)) ℂ) * Polynomial.X ^ j.1) ^ a).coeff i.1) P = 0 →
      P = 0) →
  ∀ m N : ℕ, 1 < m → 1 ≤ N →
    Set.BijOn (MvPolynomial.rename (OMA.S_mo_181518.blk N m) :
      MvPolynomial (Fin (N * m)) ℂ → MvPolynomial (Fin N) ℂ)
      (OMA.S_mo_181518.Lam N (N * m)) (OMA.S_mo_181518.Lam (m * N) N)

def H2 : Prop :=
  ∀ a b : ℕ, 1 ≤ a → 2 ≤ b →
    ∀ P : MvPolynomial (Fin (b * a + 1)) ℂ, P.IsHomogeneous b →
      MvPolynomial.aeval (fun i : Fin (b * a + 1) =>
        ((∑ j : Fin (b + 1), Polynomial.C (MvPolynomial.X j : MvPolynomial (Fin (b + 1)) ℂ) * Polynomial.X ^ j.1) ^ a).coeff i.1) P = 0 →
      P = 0

theorem main : H1 → H2 → type_of% @OMA.S_mo_181518.main :=
  fun h1 h2 => h1 h2

end OMA.R_mo_181518_R1
