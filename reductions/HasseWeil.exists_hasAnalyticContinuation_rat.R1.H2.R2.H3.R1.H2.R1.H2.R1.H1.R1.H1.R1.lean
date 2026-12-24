import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
# Cusp arcs from invariant differentials

One integral differential chart at each prime suffices. The only nonzero
reduction condition on the parameter is imposed at repeated level primes.
The formal logarithm and the additive group of arcs are constructed in H2.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
open WeierstrassCurve IsDedekindDomain NumberField Rat.HeightOneSpectrum PowerSeries
open scoped Classical

def H1 : Prop :=
  let S := fun m : ℕ => CuspForm ((CongruenceSubgroup.Gamma0 m).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2
  let c := fun {m} (g : S m) n => coeff n (UpperHalfPlane.qExpansion 1 g)
  let E := fun {m} (g : S m) => c g 1 = 1 ∧ ∀ q : ℕ, q.Prime → ∀ i : ℕ, 0 < i →
    c g (q*i) + (if q ∣ m then 0 else if q ∣ i then q * c g (i/q) else 0) = c g q * c g i
  ∀ N : ℕ, 0 < N → ∀ f : S N, E f →
  (∀ m : ℕ, 0 < m → m ∣ N → m < N → ∀ g : S m, E g → ¬ ∀ p : ℕ, p.Prime → ¬ p ∣ N → c g p = c f p) →
  ∀ a : ℕ → ℤ, (∀ n, c f n = (a n : ℂ)) →
  ∃ A : WeierstrassCurve ℚ, A.IsElliptic ∧
  ∀ (v : HeightOneSpectrum (𝓞 ℚ)) [Fintype (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))],
  let p := (primesEquiv v).val
  let _hp : Fact p.Prime := ⟨(primesEquiv v).property⟩
  let R := v.adicCompletionIntegers ℚ
  let k := IsLocalRing.ResidueField R
  let D := (((A.baseChange (v.adicCompletion ℚ)).minimal R).reduction R).toAffine
  ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (_ : Algebra k K),
  let Y := (D.baseChange K).Point
  let F := Affine.Point.map (W' := D) (FiniteField.frobeniusAlgHom k K)
  let B := PowerSeries ℤ_[p]
  let red := PowerSeries.map (PadicInt.toZMod (p := p))
  let pb := fun w x : B => subst x w * derivative ℤ_[p] x
  ∃ (r : PowerSeries (ZMod p) → Y) (w u : B) (d : ℤ),
  constantCoeff w = 1 ∧ constantCoeff u = 0 ∧ d ≠ 0 ∧
  (p^2 ∣ N → red u ≠ 0) ∧
  (∀ x, constantCoeff x = 0 → (r x = 0 ↔ x = 0) ∧ r (x^p) = F (r x)) ∧
  (∀ x y, constantCoeff x = 0 → constantCoeff y = 0 →
    ∃ z, constantCoeff z = 0 ∧ r (red z) = r (red x) - r (red y) ∧ pb w z = pb w x - pb w y) ∧
  ∀ n : ℕ, coeff n (pb w u) = (d : ℤ_[p]) * a (n+1)

def H2 : Prop :=
  ∀ (p N : ℕ) [hp : Fact p.Prime] (a : ℕ → ℤ) (Y : Type) [AddCommGroup Y] (F : Y →+ Y),
  (let B := PowerSeries ℤ_[p]
  let red := PowerSeries.map (PadicInt.toZMod (p := p))
  let pb := fun w x : B => subst x w * derivative ℤ_[p] x
  ∃ (r : PowerSeries (ZMod p) → Y) (w u : B) (d : ℤ),
  constantCoeff w = 1 ∧ constantCoeff u = 0 ∧ d ≠ 0 ∧
  (p^2 ∣ N → red u ≠ 0) ∧
  (∀ x, constantCoeff x = 0 → (r x = 0 ↔ x = 0) ∧ r (x^p) = F (r x)) ∧
  (∀ x y, constantCoeff x = 0 → constantCoeff y = 0 →
    ∃ z, constantCoeff z = 0 ∧ r (red z) = r (red x) - r (red y) ∧ pb w z = pb w x - pb w y) ∧
  ∀ n : ℕ, coeff n (pb w u) = (d : ℤ_[p]) * a (n+1)) →
  ∃ (G : Type) (_ : AddCommGroup G) (r : G →+ Y)
    (s : G →+ G) (u : G → PowerSeries ℤ_[p]) (L : PowerSeries ℚ_[p])
    (l : G →+ PowerSeries ℚ_[p]) (g : G) (d : ℤ),
    (p^2 ∣ N → r g ≠ 0) ∧ d ≠ 0 ∧ coeff 0 L = 0 ∧ coeff 1 L = 1 ∧ (∀ n : ℕ, ‖(n : ℚ_[p]) * coeff n L‖ ≤ 1) ∧
    (∀ x, constantCoeff (u x) = 0 ∧ u (s x) = expand p hp.out.ne_zero (u x) ∧
      r (s x) = F (r x) ∧
      (r x = 0 ↔ ∃ c : PowerSeries ℤ_[p], u x = p * c) ∧
      l x = subst (PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) (u x)) L) ∧
    ∀ n : ℕ, 0 < n → (n : ℚ_[p]) * coeff n (l g) = (d : ℚ_[p]) * a n


theorem main : H1 → H2 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro geometry build N hN f eig prim a ha
  obtain ⟨A, elliptic, arcs⟩ := geometry N hN f eig prim a ha
  refine ⟨A, elliptic, ?_⟩
  intro v fin p hp R k D
  obtain ⟨K, fld, algc, alg, laws⟩ := arcs v
  exact ⟨K, fld, algc, alg, build p N a (D.baseChange K).Point
    (Affine.Point.map (W' := D) (FiniteField.frobeniusAlgHom k K)) laws⟩

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
