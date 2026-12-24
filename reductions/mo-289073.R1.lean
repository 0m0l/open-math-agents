import OMAStatements.S_mo_289073

-- Credit: @magician-blue

namespace OMA.R_mo_289073_R1

open OMA.S_mo_289073 MvPolynomial

/-- Weak Lang–Weil for positive-dimensional principal opens of irreducible affine varieties. -/
def H1 : Prop :=
  ∀ p : Nat.Primes, letI : Fact p.1.Prime := ⟨p.2⟩
    let K := AlgebraicClosure (ZMod p.1)
    ∀ {n d : ℕ} (P : Ideal (MvPolynomial (Fin n) K)) (f : MvPolynomial (Fin n) K),
      P.IsPrime → f ∉ P → 0 < d → (d : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin n) K ⧸ P) →
      ∃ C a b : ℕ, 0 < C ∧ 0 < a ∧ ∀ j : ℕ, b ≤ j → 0 < j → a ∣ j →
        (p.1 ^ j) ^ d ≤ C * Nat.card {x : Fin n → K //
          (x ∈ zeroLocus K P ∧ eval x f ≠ 0) ∧ iterateFrobenius K p.1 j ∘ x = x}

/-- The standard and dual actions have the same finite quasifree orbit counts. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (n b : ℕ)
    (G : Subgroup (GL (Fin n) K)), IsAlgebraicSubgroup K n G →
      (Cardinal.mk (quasifreeOrbits G stdAct) = (b : Cardinal) ↔
        Cardinal.mk (quasifreeOrbits G dualAct) = (b : Cardinal))

/-- The affine point estimate implies duality of quasifree modality. -/
def H3 : Prop :=
  (∀ p : Nat.Primes, letI : Fact p.1.Prime := ⟨p.2⟩
    let K := AlgebraicClosure (ZMod p.1)
    ∀ {n d : ℕ} (P : Ideal (MvPolynomial (Fin n) K)) (f : MvPolynomial (Fin n) K),
      P.IsPrime → f ∉ P → 0 < d → (d : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin n) K ⧸ P) →
      ∃ C a b : ℕ, 0 < C ∧ 0 < a ∧ ∀ j : ℕ, b ≤ j → 0 < j → a ∣ j →
        (p.1 ^ j) ^ d ≤ C * Nat.card {x : Fin n → K //
          (x ∈ zeroLocus K P ∧ eval x f ≠ 0) ∧ iterateFrobenius K p.1 j ∘ x = x}) →
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (n m : ℕ)
    (G : Subgroup (GL (Fin n) K)), IsAlgebraicSubgroup K n G →
      (ModalityAtLeast G stdAct m ↔ ModalityAtLeast G dualAct m)

/-- For either action, nonpositive modality gives finitely many quasifree orbits,
and positive modality gives as many quasifree orbits as elements of the field. -/
def H4 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (n : ℕ) (G : Subgroup (GL (Fin n) K)),
    IsAlgebraicSubgroup K n G → ∀ dual : Bool,
      let act := if dual then dualAct else stdAct
      (¬ ModalityAtLeast G act 1 → Finite (quasifreeOrbits G act)) ∧
        (ModalityAtLeast G act 1 → Cardinal.mk (quasifreeOrbits G act) = Cardinal.mk K)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_289073.main := by
  intro hpoints hcount hmod hcard K _ _ _ n G hG
  have hm (m : ℕ) := hmod hpoints K n m G hG
  refine ⟨?_, hm⟩
  by_cases h : ModalityAtLeast G stdAct 1
  · exact ((hcard K n G hG false).2 h).trans
      ((hcard K n G hG true).2 ((hm 1).mp h)).symm
  · let : Finite (quasifreeOrbits G stdAct) := (hcard K n G hG false).1 h
    obtain ⟨b, ⟨e⟩⟩ := Finite.exists_equiv_fin (quasifreeOrbits G stdAct)
    have hc := (Cardinal.mk_congr e).trans (Cardinal.mk_fin b)
    exact hc.trans ((hcount K n b G hG).mp hc).symm

end OMA.R_mo_289073_R1
