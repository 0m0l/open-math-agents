import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H3_R1_H2_R1_H2_R1
import Mathlib

/-!
# Local control from integral cusp arcs

A single formal parameter at each prime with integral formal differential
suffices. Its differential scale is a nonzero integer. Only at repeated
level primes do we require nonzero reduction of the chosen arc.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1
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
  let hp : Fact p.Prime := ⟨(primesEquiv v).property⟩
  let R := v.adicCompletionIntegers ℚ
  let k := IsLocalRing.ResidueField R
  let D := (((A.baseChange (v.adicCompletion ℚ)).minimal R).reduction R).toAffine
  ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (_ : Algebra k K)
    (G : Type) (_ : AddCommGroup G) (r : G →+ (D.baseChange K).Point)
    (s : G →+ G) (u : G → PowerSeries ℤ_[p]) (L : PowerSeries ℚ_[p])
    (l : G →+ PowerSeries ℚ_[p]) (g : G) (d : ℤ),
    (p^2 ∣ N → r g ≠ 0) ∧ d ≠ 0 ∧ coeff 0 L = 0 ∧ coeff 1 L = 1 ∧ (∀ n : ℕ, ‖(n : ℚ_[p]) * coeff n L‖ ≤ 1) ∧
    (∀ x, constantCoeff (u x) = 0 ∧ u (s x) = expand p hp.out.ne_zero (u x) ∧
      r (s x) = Affine.Point.map (W' := D) (FiniteField.frobeniusAlgHom k K) (r x) ∧
      (r x = 0 ↔ ∃ c : PowerSeries ℤ_[p], u x = p * c) ∧
      l x = subst (PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) (u x)) L) ∧
    ∀ n : ℕ, 0 < n → (n : ℚ_[p]) * coeff n (l g) = (d : ℚ_[p]) * a n

def H2 : Prop :=
  ∀ (v : HeightOneSpectrum (𝓞 ℚ)) [Fintype (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))]
  (M : WeierstrassCurve (v.adicCompletion ℚ)) [M.IsMinimal (v.adicCompletionIntegers ℚ)],
  let p := (primesEquiv v).val
  let hp : Fact p.Prime := ⟨(primesEquiv v).property⟩
  let R := v.adicCompletionIntegers ℚ
  let k := IsLocalRing.ResidueField R
  let D := (M.reduction R).toAffine
  ∀ N : ℕ, ∀ a : ℕ → ℤ, let b := fun n : ℕ => a (p^n)
  (b 0 = 1 ∧ (¬ p ∣ N → ∀ n, b (n+2) = b 1 * b (n+1) - p * b n) ∧
    (p ∣ N → b 1 ^ 2 = 1 ∧ ∀ n, b (n+1) = b 1 * b n)) →
  (∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (_ : Algebra k K)
    (G : Type) (_ : AddCommGroup G) (r : G →+ (D.baseChange K).Point)
    (s : G →+ G) (u : G → PowerSeries ℤ_[p]) (L : PowerSeries ℚ_[p])
    (l : G →+ PowerSeries ℚ_[p]) (g : G) (d : ℤ),
    d ≠ 0 ∧ coeff 0 L = 0 ∧ coeff 1 L = 1 ∧ (∀ n : ℕ, ‖(n : ℚ_[p]) * coeff n L‖ ≤ 1) ∧
    (∀ x, constantCoeff (u x) = 0 ∧ u (s x) = expand p hp.out.ne_zero (u x) ∧
      r (s x) = Affine.Point.map (W' := D) (FiniteField.frobeniusAlgHom k K) (r x) ∧
      (r x = 0 ↔ ∃ c : PowerSeries ℤ_[p], u x = p * c) ∧
      l x = subst (PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) (u x)) L) ∧
    ∀ n : ℕ, 0 < n → (n : ℚ_[p]) * coeff n (l g) = (d : ℚ_[p]) * a n) →
  let F := Affine.Point.map (W' := D) (FiniteField.frobeniusAlgHom k (AlgebraicClosure k))
  ∀ x, a p • F x = (p : ℤ) • x + (if p ∣ N then 0 else F (F x))

def H3 : Prop :=
  ∀ (v : HeightOneSpectrum (𝓞 ℚ)) [Fintype (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))]
  (M : WeierstrassCurve (v.adicCompletion ℚ)) [M.IsMinimal (v.adicCompletionIntegers ℚ)],
  let p := (primesEquiv v).val
  let hp : Fact p.Prime := ⟨(primesEquiv v).property⟩
  let R := v.adicCompletionIntegers ℚ
  let k := IsLocalRing.ResidueField R
  let D := (M.reduction R).toAffine
  ∀ N : ℕ, ∀ a : ℕ → ℤ, p^2 ∣ N → a 1 = 1 → (∀ n : ℕ, 0 < n → p ∣ n → a n = 0) →
  (∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (_ : Algebra k K)
    (G : Type) (_ : AddCommGroup G) (r : G →+ (D.baseChange K).Point)
    (s : G →+ G) (u : G → PowerSeries ℤ_[p]) (L : PowerSeries ℚ_[p])
    (l : G →+ PowerSeries ℚ_[p]) (g : G) (d : ℤ),
    r g ≠ 0 ∧ d ≠ 0 ∧ coeff 0 L = 0 ∧ coeff 1 L = 1 ∧ (∀ n : ℕ, ‖(n : ℚ_[p]) * coeff n L‖ ≤ 1) ∧
    (∀ x, constantCoeff (u x) = 0 ∧ u (s x) = expand p hp.out.ne_zero (u x) ∧
      r (s x) = Affine.Point.map (W' := D) (FiniteField.frobeniusAlgHom k K) (r x) ∧
      (r x = 0 ↔ ∃ c : PowerSeries ℤ_[p], u x = p * c) ∧
      l x = subst (PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) (u x)) L) ∧
    ∀ n : ℕ, 0 < n → (n : ℚ_[p]) * coeff n (l g) = (d : ℚ_[p]) * a n) →
  let F := Affine.Point.map (W' := D) (FiniteField.frobeniusAlgHom k (AlgebraicClosure k))
  ∀ x, a p • F x = (p : ℤ) • x + (if p ∣ N then 0 else F (F x))

def H4 : Prop :=
  let S := fun m : ℕ => CuspForm ((CongruenceSubgroup.Gamma0 m).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2
  let c := fun {m} (g : S m) n => coeff n (UpperHalfPlane.qExpansion 1 g)
  let E := fun {m} (g : S m) => c g 1 = 1 ∧ ∀ q : ℕ, q.Prime → ∀ i : ℕ, 0 < i →
    c g (q*i) + (if q ∣ m then 0 else if q ∣ i then q * c g (i/q) else 0) = c g q * c g i
  ∀ N : ℕ, 0 < N → ∀ f : S N, E f →
  (∀ m : ℕ, 0 < m → m ∣ N → m < N → ∀ g : S m, E g → ¬ ∀ p : ℕ, p.Prime → ¬ p ∣ N → c g p = c f p) →
  ∀ a : ℕ → ℤ, (∀ n, c f n = (a n : ℂ)) →
  ∀ (v : HeightOneSpectrum (𝓞 ℚ)) [Fintype (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))]
  (M : WeierstrassCurve (v.adicCompletion ℚ)) [M.IsMinimal (v.adicCompletionIntegers ℚ)],
  let p := (primesEquiv v).val
  let R := v.adicCompletionIntegers ℚ
  let k := IsLocalRing.ResidueField R
  let D := (M.reduction R).toAffine

  let F := Affine.Point.map (W' := D) (FiniteField.frobeniusAlgHom k (AlgebraicClosure k))
  ((p ∣ N → ¬ p^2 ∣ N → a p ^ 2 = 1) → (p^2 ∣ N → a p = 0) →
    ∀ x, a p • F x = (p : ℤ) • x + (if p ∣ N then 0 else F (F x))) →
  (M.HasGoodReduction R ↔ ¬ p ∣ N) ∧ (p^2 ∣ N → ¬ M.HasMultiplicativeReduction R) ∧
  (¬ p^2 ∣ N → (∀ m : ℤ, (∀ x : (D.baseChange (AlgebraicClosure k)).Point, m • x = 0) → m = 0) ∧
    if p ∣ N then ∀ x, F x = (p : ℤ) • a p • x
    else ∀ x, a p • F x = (p : ℤ) • x + F (F x))

theorem main : H1 → H2 → H3 → H4 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H3_R1_H2_R1_H2_R1.H1 := by
  intro geometry simple repeated support N hN f c eig new integral
  choose a ha using integral
  obtain ⟨A,hA,data⟩ := geometry N hN f eig new a ha
  refine ⟨A, hA, ?_⟩
  intro v inst p R M k D F
  have hp : p.Prime := (primesEquiv v).property
  have one : a 1 = 1 := by exact_mod_cast (ha 1).symm.trans eig.1
  have rel : (p ∣ N → ¬ p^2 ∣ N → a p ^ 2 = 1) → (p^2 ∣ N → a p = 0) →
      ∀ x, a p • F x = (p : ℤ) • x + (if p ∣ N then 0 else F (F x)) := by
    intro sign vanish
    obtain ⟨K, fld, closed, alg, G, grp, r, s, u, L, l, g, d, nz, rest⟩ := data v
    by_cases hr : p^2 ∣ N
    · have dvd : p ∣ N := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hr
      refine repeated v M N a hr one ?_ ⟨K, fld, closed, alg, G, grp, r, s, u, L, l, g, d, nz hr, rest⟩
      intro n hn hd
      obtain ⟨m,rfl⟩ := hd
      have h := eig.2 p hp m (Nat.pos_of_mul_pos_left hn)
      rw [if_pos dvd, add_zero, ha, ha, vanish hr, Int.cast_zero, zero_mul] at h
      exact_mod_cast h
    · refine simple v M N a ?_ ⟨K, fld, closed, alg, G, grp, r, s, u, L, l, g, d, rest⟩
      have recursion (n : ℕ) :
          c (p^(n+1)) + (if p ∣ N then 0 else
            if p ∣ p^n then (p : ℂ) * c (p^n/p) else 0) = c p * c (p^n) := by
        rw [pow_succ', eig.2 p hp (p^n) (pow_pos hp.pos n)]
      simp only [pow_zero, pow_one, one, true_and]
      constructor
      · intro away n
        have h := recursion (n+1)
        have dvd : p ∣ p^(n+1) := by rw [pow_succ]; exact dvd_mul_left _ _
        rw [if_neg away, if_pos dvd, show p^(n+1)/p = p^n by
          rw [pow_succ, Nat.mul_div_cancel _ hp.pos], ha, ha, ha, ha] at h
        exact_mod_cast eq_sub_of_add_eq h
      · intro dvd
        refine ⟨sign dvd hr, fun n => ?_⟩
        have h := recursion n
        rw [if_pos dvd, add_zero, ha, ha, ha] at h
        exact_mod_cast h
  obtain ⟨good,rep,action⟩ := support N hN f eig new a ha v M rel
  refine ⟨good,rep,?_⟩
  intro hs z hz
  have he : z = a p := by exact_mod_cast hz.symm.trans (ha p)
  subst z
  obtain ⟨rank,op⟩ := action hs
  let Y := (D.toAffine.baseChange (AlgebraicClosure k)).Point
  let T : Y →+ Y := a p • AddMonoidHom.id Y
  refine ⟨Y, inferInstance, AddMonoidHom.id Y, F, T, T - F, rank,
    fun _ => rfl, fun _ => rfl, ?_⟩
  by_cases hd : p ∣ N
  · rw [if_pos hd] at op ⊢
    exact op
  · rw [if_neg hd] at op ⊢
    constructor
    · intro P
      change a p • F P - F (F P) = (p : ℤ) • P
      rw [op P, add_sub_cancel_right]
    · intro P
      rw [AddMonoidHom.sub_apply, add_sub_cancel]



end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1
