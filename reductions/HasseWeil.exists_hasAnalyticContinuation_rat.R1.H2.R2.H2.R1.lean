import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2

-- Reduction HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1 of step HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2
-- Credit: @drdedge

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1

/-- Semistable modularity away from the conductor, with the normalized
Hecke relations written on Fourier coefficients (including U at bad primes). -/
def H1 : Prop :=
  ∀ (W : WeierstrassCurve ℤ), W.Δ ≠ 0 →
    (∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ W.c₄ ∧ (p : ℤ) ∣ W.Δ)) →
    ∃ N : ℕ, 0 < N ∧ Squarefree N ∧
      (∀ p : ℕ, p.Prime → (p ∣ N ↔ (p : ℤ) ∣ W.Δ)) ∧
      ∃ (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
        let a := fun n : ℕ => (UpperHalfPlane.qExpansion 1 f).coeff n
        a 1 = 1 ∧
        (∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n) ∧
        (∀ p : ℕ, p.Prime → ∀ k : ℕ,
          a (p ^ (k + 2)) = a p * a (p ^ (k + 1)) -
            (if (p : ℤ) ∣ W.Δ then 0 else (p : ℂ)) * a (p ^ k)) ∧
        (∀ p : ℕ, [Fact p.Prime] → ¬ (p : ℤ) ∣ W.Δ →
          a p = ((p : ℂ) + 1 - Nat.card (W.baseChange (ZMod p)).toAffine.Point))

/-- Local compatibility at multiplicative primes. The squarefree level is
exact to exclude oldform stabilizations at extraneous primes. -/
def H2 : Prop :=
  ∀ (W : WeierstrassCurve ℤ), W.Δ ≠ 0 →
    (∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ W.c₄ ∧ (p : ℤ) ∣ W.Δ)) →
    ∀ N : ℕ, (0 < N ∧ Squarefree N ∧
      (∀ p : ℕ, p.Prime → (p ∣ N ↔ (p : ℤ) ∣ W.Δ))) →
      ∀ (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
        (let a := fun n : ℕ => (UpperHalfPlane.qExpansion 1 f).coeff n
        a 1 = 1 ∧
        (∀ m n : ℕ, m.Coprime n → a (m * n) = a m * a n) ∧
        (∀ p : ℕ, p.Prime → ∀ k : ℕ,
          a (p ^ (k + 2)) = a p * a (p ^ (k + 1)) -
            (if (p : ℤ) ∣ W.Δ then 0 else (p : ℂ)) * a (p ^ k)) ∧
        (∀ p : ℕ, [Fact p.Prime] → ¬ (p : ℤ) ∣ W.Δ →
          a p = ((p : ℂ) + 1 - Nat.card (W.baseChange (ZMod p)).toAffine.Point))) →
        ∀ p : ℕ, p.Prime → (p : ℤ) ∣ W.Δ →
          (UpperHalfPlane.qExpansion 1 f).coeff p = ((W.baseChange ℚ).LFunction p : ℂ)

/-- Arithmetic Euler factors over the rationals, with no modular form input. -/
def H3 : Prop :=
  ∀ (W : WeierstrassCurve ℤ), W.Δ ≠ 0 →
    (∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ W.c₄ ∧ (p : ℤ) ∣ W.Δ)) →
    let a := fun n : ℕ => ((W.baseChange ℚ).LFunction n : ℂ)
    a 1 = 1 ∧
    (∀ p : ℕ, [Fact p.Prime] → ¬ (p : ℤ) ∣ W.Δ →
      a p = ((p : ℂ) + 1 - Nat.card (W.baseChange (ZMod p)).toAffine.Point)) ∧
    (∀ p : ℕ, p.Prime → ∀ k : ℕ,
      a (p ^ (k + 2)) = a p * a (p ^ (k + 1)) -
        (if (p : ℤ) ∣ W.Δ then 0 else (p : ℂ)) * a (p ^ k))

theorem main : H1 → H2 → H3 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2.H2 := by
  intro modular localCompat euler W hΔ hs
  obtain ⟨N, hN, hsq, hlevel, f, hf⟩ := modular W hΔ hs
  have bad := localCompat W hΔ hs N ⟨hN, hsq, hlevel⟩ f hf
  obtain ⟨hone, hmul, hrec, hgood⟩ := hf
  obtain ⟨eone, egood, erec⟩ := euler W hΔ hs
  refine ⟨N, hN, f, hone, hmul, ?_⟩
  intro p hp
  let hpFact : Fact p.Prime := ⟨hp⟩
  have first : (UpperHalfPlane.qExpansion 1 f).coeff p =
      ((W.baseChange ℚ).LFunction p : ℂ) := by
    by_cases h : (p : ℤ) ∣ W.Δ
    · exact bad p hp h
    · exact (hgood p h).trans (egood p h).symm
  have pair (k : ℕ) :
      (UpperHalfPlane.qExpansion 1 f).coeff (p ^ k) = ((W.baseChange ℚ).LFunction (p ^ k) : ℂ) ∧
      (UpperHalfPlane.qExpansion 1 f).coeff (p ^ (k + 1)) =
        ((W.baseChange ℚ).LFunction (p ^ (k + 1)) : ℂ) := by
    induction k with
    | zero => simpa only [Nat.zero_add, pow_zero, pow_one] using And.intro (hone.trans eone.symm) first
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      exact (hrec p hp k).trans ((congrArg₂ (· - ·)
        (congrArg₂ (· * ·) first ih.2) (congrArg₂ (· * ·) rfl ih.1)).trans (erec p hp k).symm)
  exact fun k _ => (pair k).1

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1
