import Mathlib.Analysis.VonNeumannAlgebra.Basic

namespace OMA.S_mo_322569

/-- A functional `tr : (H →L[ℂ] H) → ℂ` restricts to a faithful normal (ultraweakly continuous)
tracial state on a von Neumann algebra `A`. -/
def IsNormalTracialStateOn {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : VonNeumannAlgebra H) (tr : (H →L[ℂ] H) → ℂ) : Prop :=
  tr 1 = 1 ∧
    (∀ x ∈ A, ∀ y ∈ A, tr (x + y) = tr x + tr y) ∧
    (∀ (c : ℂ), ∀ x ∈ A, tr (c • x) = c * tr x) ∧
    (∀ x ∈ A, 0 ≤ (tr (star x * x)).re ∧ (tr (star x * x)).im = 0) ∧
    (∀ x ∈ A, tr (star x * x) = 0 → x = 0) ∧
    (∀ x ∈ A, ∀ y ∈ A, tr (x * y) = tr (y * x)) ∧
    ∃ xi : ℕ → H, Summable (fun n => ‖xi n‖ ^ 2) ∧
      ∀ x ∈ A, HasSum (fun n => @inner ℂ H _ (xi n) (x (xi n))) (tr x)

/-- A von Neumann algebra `A` on `H` is a type `II_1` factor: it has trivial center `ℂ • 1`, is
infinite-dimensional over `ℂ`, and admits a faithful normal tracial state. -/
def IsII1Factor {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : VonNeumannAlgebra H) : Prop :=
  (∀ z : H →L[ℂ] H, z ∈ A → z ∈ A.commutant → ∃ c : ℂ, z = c • 1) ∧
    ¬ Module.Finite ℂ A.toSubalgebra ∧
    ∃ tr : (H →L[ℂ] H) → ℂ, IsNormalTracialStateOn A tr

/-- `E` restricts to a faithful positive unital `A`-`A`-bimodule conditional expectation from a von
Neumann algebra `B` onto a unital von Neumann subalgebra `A ≤ B`. -/
def IsConditionalExpectation {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A B : VonNeumannAlgebra H) (E : (H →L[ℂ] H) → (H →L[ℂ] H)) : Prop :=
  A ≤ B ∧
    (∀ x ∈ B, E x ∈ A) ∧
    (∀ a ∈ A, E a = a) ∧
    (∀ x ∈ B, ∀ y ∈ B, E (x + y) = E x + E y) ∧
    (∀ (c : ℂ), ∀ x ∈ B, E (c • x) = c • E x) ∧
    (∀ x ∈ B, E (star x) = star (E x)) ∧
    (∀ a₁ ∈ A, ∀ x ∈ B, ∀ a₂ ∈ A, E (a₁ * x * a₂) = a₁ * E x * a₂) ∧
    (∀ x ∈ B, ∀ xi : H, 0 ≤ (@inner ℂ H _ xi (E (star x * x) xi)).re) ∧
    (∀ x ∈ B, E (star x * x) = 0 → x = 0)

/-- `(A ≤ B ≤ C, e)` is a Jones basic construction with respect to the conditional expectation `E`:
`e ∈ C` is an orthogonal projection commuting with `A`, implementing `E` via `e x e = E(x) e`,
separating `A`, and generating `C` together with `B` as a von Neumann algebra. -/
def IsJonesBasicConstruction {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A B C : VonNeumannAlgebra H) (E : (H →L[ℂ] H) → (H →L[ℂ] H))
    (e : H →L[ℂ] H) : Prop :=
  IsConditionalExpectation A B E ∧
    B ≤ C ∧
    e ∈ C ∧
    star e = e ∧
    e * e = e ∧
    (∀ a ∈ A, e * a = a * e) ∧
    (∀ x ∈ B, e * x * e = E x * e) ∧
    (∀ a ∈ A, a * e = 0 → a = 0) ∧
    Set.centralizer (Set.centralizer ((B : Set (H →L[ℂ] H)) ∪ {e})) = (C : Set (H →L[ℂ] H))

/-- A finite family `lam : Fin m → H →L[ℂ] H` in `B` is a right Pimsner-Popa basis with respect to
the Jones projection `e` if `∑ i, star (lam i) * e * lam i = 1`. -/
def IsRightPimsnerPopaBasis {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (B : VonNeumannAlgebra H) (e : H →L[ℂ] H) {m : ℕ}
    (lam : Fin m → H →L[ℂ] H) : Prop :=
  (∀ i : Fin m, lam i ∈ B) ∧ ∑ i : Fin m, star (lam i) * e * lam i = 1

/-- A finite-index Markov Jones tower `N ≤ M 0 ≤ M 1 ≤ M 2 ≤ ...` of type `II_1` factors on `H`
of Jones index `idx ≥ 1`, with compatible faithful normal Markov trace `tr`, trace-preserving
conditional expectations `E k`, Jones projections `e k ∈ M (k + 1)`, and a finite right
Pimsner-Popa basis at every step. -/
def IsFiniteIndexJonesTower {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (N : VonNeumannAlgebra H) (M : ℕ → VonNeumannAlgebra H)
    (tr : (H →L[ℂ] H) → ℂ) (E : ℕ → (H →L[ℂ] H) → (H →L[ℂ] H)) (e : ℕ → H →L[ℂ] H)
    (idx : ℝ) : Prop :=
  1 ≤ idx ∧
    IsII1Factor N ∧
    (∀ k : ℕ, IsII1Factor (M k)) ∧
    IsNormalTracialStateOn N tr ∧
    (∀ k : ℕ, IsNormalTracialStateOn (M k) tr) ∧
    IsJonesBasicConstruction N (M 0) (M 1) (E 0) (e 0) ∧
    (∀ k : ℕ, IsJonesBasicConstruction (M k) (M (k + 1)) (M (k + 2)) (E (k + 1)) (e (k + 1))) ∧
    (∀ k : ℕ, ∀ x ∈ M k, tr (E k x) = tr x) ∧
    (∀ k : ℕ, ∀ x ∈ M k, tr (x * e k) = ((idx⁻¹ : ℝ) : ℂ) * tr x) ∧
    (∀ k : ℕ, ∃ (m : ℕ) (lam : Fin m → H →L[ℂ] H), IsRightPimsnerPopaBasis (M k) (e k) lam)

/-- `(M0.commutant ≤ N.commutant ≤ C', eDual)` is a finite-index Jones basic construction for the
commutant inclusion `M0' ≤ N'` associated to the canonical Pimsner-Popa dual conditional
expectation `EDual(y) = idx⁻¹ • ∑ i, star (lam i) * y * lam i`, admitting a Markov dual
conditional expectation `EN : C' → N'` with `EN(eDual) = idx⁻¹ • 1` and a finite right
Pimsner-Popa basis in `N'`. -/
def IsDualCommutantBasicConstruction {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (N M0 C' : VonNeumannAlgebra H) (e0 : H →L[ℂ] H) (idx : ℝ)
    (EDual : (H →L[ℂ] H) → (H →L[ℂ] H)) (eDual : H →L[ℂ] H) : Prop :=
  IsJonesBasicConstruction M0.commutant N.commutant C' EDual eDual ∧
    (∀ (m : ℕ) (lam : Fin m → H →L[ℂ] H), IsRightPimsnerPopaBasis M0 e0 lam →
      ∀ y ∈ N.commutant, EDual y = ((idx⁻¹ : ℝ) : ℂ) • ∑ i : Fin m, star (lam i) * y * lam i) ∧
    (∃ EN : (H →L[ℂ] H) → (H →L[ℂ] H),
      IsConditionalExpectation N.commutant C' EN ∧ EN eDual = ((idx⁻¹ : ℝ) : ℂ) • 1) ∧
    (∃ (m : ℕ) (mu : Fin m → H →L[ℂ] H), IsRightPimsnerPopaBasis N.commutant eDual mu)

/-- Does every finite-index unital inclusion `N ≤ M` of type `II_1` factors (with Jones tower `M_k`)
admit a finite right Pimsner-Popa basis of `M' ≤ N'` whose elements all lie in the union
`⋃ k, (N' ∩ M_k)` of higher relative commutants? -/
theorem main :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N : VonNeumannAlgebra H) (M : ℕ → VonNeumannAlgebra H) (tr : (H →L[ℂ] H) → ℂ)
    (E : ℕ → (H →L[ℂ] H) → (H →L[ℂ] H)) (e : ℕ → H →L[ℂ] H) (idx : ℝ)
    (C' : VonNeumannAlgebra H) (EDual : (H →L[ℂ] H) → (H →L[ℂ] H)) (eDual : H →L[ℂ] H),
    IsFiniteIndexJonesTower N M tr E e idx →
    IsDualCommutantBasicConstruction N (M 0) C' (e 0) idx EDual eDual →
    ∃ (m : ℕ) (mu : Fin m → H →L[ℂ] H),
      IsRightPimsnerPopaBasis N.commutant eDual mu ∧
        ∀ j : Fin m, ∃ k : ℕ, mu j ∈ N.commutant ∧ mu j ∈ M k := by
  sorry

end OMA.S_mo_322569
