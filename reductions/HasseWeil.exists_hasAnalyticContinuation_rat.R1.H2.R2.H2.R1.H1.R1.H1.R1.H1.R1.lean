import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H1_R1_H1_R1
import Mathlib

-- Reduction HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H1.R1.H1.R1.H1.R1
-- Credit: @drdedge

/-!
# Residual modularity from the case of one irreducible Frobenius

A single good point count gives an integer discriminant which is not
a square. There are arbitrarily large primes ℓ where it remains nonsquare.
Only these ℓ need a classical residual eigenform. Its eigenvalues may
lie in a number field, with congruences taken at a place over ℓ.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1

open UniqueFactorizationMonoid

/-- Classical weight-two residual modularity in the case of an irreducible
Frobenius polynomial at some good prime. The hypothesis asks only for the
good eigenvalues and their congruences at finitely many primes. -/
def H1 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 →
    (∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ W.c₄ ∧ (p : ℤ) ∣ W.Δ)) →
    ∀ B : ℕ, ∃ c : ℕ, ∀ ℓ : ℕ, c < ℓ → 3 < ℓ → ℓ.Prime → ¬ (ℓ : ℤ) ∣ W.Δ →
    (∃ p : ℕ, ∃ _hp : Fact p.Prime, p ≠ ℓ ∧ ¬ (p : ℤ) ∣ W.Δ ∧
      ¬ IsSquare (((p : ZMod ℓ) + 1 - Nat.card (W.baseChange (ZMod p)).toAffine.Point)^2 - 4*p)) →
    ∃ D : ℕ, 0 < D ∧ D ∣ radical W.Δ.natAbs ∧
    ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 D).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
      let a := fun n : ℕ => (UpperHalfPlane.qExpansion 1 f).coeff n
      a 1 = 1 ∧ ∀ p : ℕ, [Fact p.Prime] → p ≤ B → p ≠ ℓ → ¬ (p : ℤ) ∣ W.Δ →
        ∃ x : integralClosure ℤ ℂ, (∃ P : Ideal (integralClosure ℤ ℂ), P.IsPrime ∧
          (ℓ : integralClosure ℤ ℂ) ∈ P ∧
          x - ((p : integralClosure ℤ ℂ) + 1 - (Nat.card (W.baseChange (ZMod p)).toAffine.Point : integralClosure ℤ ℂ)) ∈ P) ∧
        ∀ n : ℕ, 0 < n → a (p*n) =
          x.val * a n - (if p ∣ n then (p : ℂ) * a (n/p) else 0)

/-- Unbounded primes of nonsquare reduction. -/
def H2 : Prop :=
  ∀ d : ℤ, ¬ IsSquare d → ∀ b : ℕ,
    ∃ ℓ : ℕ, b < ℓ ∧ ℓ.Prime ∧ ¬ IsSquare (d : ZMod ℓ)

/-- A prime point count has nonsquare Frobenius discriminant over the integers.
The elementary two-ordinates bound suffices. -/
def H3 : Prop :=
  ∀ p : ℕ, [Fact p.Prime] → ∀ W : WeierstrassCurve (ZMod p),
    ¬ IsSquare (((p : ℤ) + 1 - Nat.card W.toAffine.Point)^2 - 4*p)

theorem main : H1 → H2 → H3 →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H1_R1_H1_R1.H1 := by
  intro serre nonresidue pointCount W hΔ hs B b
  have dh : 0 < W.Δ.natAbs := Int.natAbs_pos.mpr hΔ
  obtain ⟨p, hp, hp'⟩ := Nat.exists_infinite_primes (W.Δ.natAbs + 1)
  have good : ¬ (p : ℤ) ∣ W.Δ := by
    intro h
    have h' : p ∣ W.Δ.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr h
    exact (Nat.not_le.mpr hp) (Nat.le_of_dvd dh h')
  let fact : Fact p.Prime := ⟨hp'⟩
  obtain ⟨c, hc⟩ := serre W hΔ hs B
  obtain ⟨ℓ, hl, prime, nonsq⟩ :=
    nonresidue _ (pointCount p (W.baseChange (ZMod p))) (B + b + p + c + 3)
  have away : ¬ (ℓ : ℤ) ∣ W.Δ := by
    intro h
    have h' : ℓ ∣ W.Δ.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr h
    have := Nat.le_of_dvd dh h'
    omega
  obtain ⟨D, hD, hd, f, h1, eig⟩ :=
    hc ℓ (by omega) (by omega) prime away ⟨p, fact, by omega, good, by push_cast at nonsq; exact nonsq⟩
  refine ⟨ℓ, by omega, prime, D, hD, hd, f, h1, ?_⟩
  intro q hq hB hgood
  obtain ⟨x, ⟨P, primeP, hℓ, hδ⟩, he⟩ := eig q hB (by omega) hgood
  let t : integralClosure ℤ ℂ := (q : integralClosure ℤ ℂ) + 1 - (Nat.card (W.baseChange (ZMod q)).toAffine.Point :
    integralClosure ℤ ℂ)
  refine ⟨x - t, ?_, ?_⟩
  · rintro ⟨a, c, h⟩
    have mem := P.add_mem (P.mul_mem_left a hℓ) (P.mul_mem_left c hδ)
    change a * (ℓ : integralClosure ℤ ℂ) + c * (x - t) ∈ P at mem
    rw [h] at mem
    exact primeP.ne_top ((Ideal.eq_top_iff_one P).mpr mem)
  · intro n hn
    have e : (q : ℂ) + 1 - Nat.card (W.baseChange (ZMod q)).toAffine.Point + (x - t).val =
        x.val := by
      simp [t]
    rw [e]
    exact he n hn

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R1
