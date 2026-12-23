import OMAReductions.R_OeisA69191_conjecture_1_R2
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic

/-!
# Prime-field certificates for absence of opposite roots

For each order, find a prime over which the characteristic polynomial
and its reflection have no common factor. Mapping the resultant to that
field shows the integer resultant is nonzero. It remains nonzero over
the reals, excluding the desired pair of roots. The two hypotheses
treat the square and rectangular parity-block cases separately.
-/


open Polynomial Matrix

namespace OMA.R_OeisA69191_conjecture_1_R2_H1_R1

theorem map_isCoprime_monic {A K F : Type*} [CommRing A] [Field K] [Field F]
    (φ : A →+* K) (ψ : A →+* F) (hψinj : Function.Injective ψ) {P Q : A[X]} (hP : P.Monic) (hQ : Q.Monic)
    (h : IsCoprime (P.map φ) (Q.map φ)) :
    IsCoprime (P.map ψ) (Q.map ψ) := by
  have hresφ : φ (P.resultant Q) ≠ 0 := by
    have hn := Polynomial.resultant_ne_zero _ _ h
    rwa [hP.natDegree_map φ, hQ.natDegree_map φ, Polynomial.resultant_map_map] at hn
  have hres : P.resultant Q ≠ 0 := by
    intro hz
    exact hresφ (by rw [hz, map_zero])
  by_contra hc
  have hz : (P.map ψ).resultant (Q.map ψ) = 0 :=
    Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inl ((hP.map ψ).ne_zero), hc⟩
  rw [hP.natDegree_map ψ, hQ.natDegree_map ψ, Polynomial.resultant_map_map] at hz
  exact hres (hψinj (hz.trans (map_zero ψ).symm))

private theorem charpoly_neg_isRoot {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (x : K) :
    ((-A).charpoly).IsRoot x ↔ A.charpoly.IsRoot (-x) := by
  simp only [Polynomial.IsRoot, Matrix.eval_charpoly]
  have he : Matrix.scalar (Fin n) x - (-A) = -(Matrix.scalar (Fin n) (-x) - A) := by
    ext i j
    by_cases hij : i = j
    · subst j; simp [Matrix.scalar_apply, add_comm]
    · simp [Matrix.scalar_apply, hij]
  rw [he, Matrix.det_neg]
  simp

private theorem primeMatrix_map {R S : Type*} [Ring R] [Ring S]
    (n : ℕ) (f : R →+* S) :
    (OeisA69191.primeMatrix R n).map f = OeisA69191.primeMatrix S n := by
  ext i j
  simp only [Matrix.map_apply, OeisA69191.primeMatrix]
  split <;> simp

private theorem map_neg_matrix {R S : Type*} [Ring R] [Ring S] {n : ℕ}
    (f : R →+* S) (M : Matrix (Fin n) (Fin n) R) :
    (-M).map f = -(M.map f) := by
  ext i j
  simp

theorem no_opposite_of_modular_coprime (p n : ℕ) [Fact p.Prime]
    (hc : IsCoprime (OeisA69191.primeMatrix (ZMod p) n).charpoly
      (-(OeisA69191.primeMatrix (ZMod p) n)).charpoly) :
    ∀ x : ℝ, (OeisA69191.primeMatrix ℝ n).charpoly.IsRoot x →
      ¬ (OeisA69191.primeMatrix ℝ n).charpoly.IsRoot (-x) := by
  let A := OeisA69191.primeMatrix ℤ n
  let φ : ℤ →+* ZMod p := Int.castRingHom _
  let ψ : ℤ →+* ℝ := Int.castRingHom _
  have hcφ : IsCoprime (A.charpoly.map φ) ((-A).charpoly.map φ) := by
    simpa only [← Matrix.charpoly_map, map_neg_matrix, A, primeMatrix_map] using hc
  have hψ := map_isCoprime_monic φ ψ Int.cast_injective A.charpoly_monic (-A).charpoly_monic hcφ
  simp only [← Matrix.charpoly_map, map_neg_matrix, A, primeMatrix_map] at hψ
  intro x hx hneg
  have hx' := (charpoly_neg_isRoot (OeisA69191.primeMatrix ℝ n) x).mpr hneg
  obtain ⟨f, g, hfg⟩ := hψ
  have hval := congrArg (Polynomial.eval x) hfg
  simp [hx.eq_zero, hx'.eq_zero] at hval

theorem reflected_charpoly {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    A.charpoly.comp (-X) = (-1 : R[X])^n * (-A).charpoly := by
  let f : R[X] →+* R[X] := Polynomial.eval₂RingHom Polynomial.C (-X)
  change f A.charmatrix.det = _
  rw [RingHom.map_det]
  have hf : A.charmatrix.map f = -(-A).charmatrix := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [Matrix.charmatrix, f, add_comm, sub_eq_add_neg]
    · simp [Matrix.charmatrix, f, hij]
  simp only [RingHom.mapMatrix_apply, hf, Matrix.det_neg, Fintype.card_fin, Matrix.charpoly]

theorem no_opposite_of_modular_reflected_coprime (p n : ℕ) [Fact p.Prime]
    (hc : IsCoprime (OeisA69191.primeMatrix (ZMod p) n).charpoly
      ((OeisA69191.primeMatrix (ZMod p) n).charpoly.comp (-X))) :
    ∀ x : ℝ, (OeisA69191.primeMatrix ℝ n).charpoly.IsRoot x →
      ¬ (OeisA69191.primeMatrix ℝ n).charpoly.IsRoot (-x) := by
  apply no_opposite_of_modular_coprime p n
  obtain ⟨f, g, hfg⟩ := hc
  exact ⟨f, g*((-1)^n), by simpa only [reflected_charpoly, mul_assoc] using hfg⟩


/-- A modular certificate for each even order. -/
def H1 : Prop := ∀ m : ℕ, 24 ≤ 2*m →
  ∃ p : ℕ, 2*m < p ∧ p.Prime ∧
    let f := (OeisA69191.primeMatrix (ZMod p) (2*m)).charpoly
    IsCoprime f (f.comp (-X))

/-- A modular certificate for each odd order. -/
def H2 : Prop := ∀ m : ℕ, 24 ≤ 2*m+1 →
  ∃ p : ℕ, 2*m+1 < p ∧ p.Prime ∧
    let f := (OeisA69191.primeMatrix (ZMod p) (2*m+1)).charpoly
    IsCoprime f (f.comp (-X))

theorem main : H1 → H2 → OMA.R_OeisA69191_conjecture_1_R2.H1 := by
  intro he ho n hn
  obtain ⟨m, rfl | rfl⟩ : ∃ m : ℕ, n = 2*m ∨ n = 2*m+1 :=
    ⟨n/2, by omega⟩
  · obtain ⟨p, _, hp, hc⟩ := he m hn
    let _ : Fact p.Prime := ⟨hp⟩
    exact no_opposite_of_modular_reflected_coprime p (2*m) hc
  · obtain ⟨p, _, hp, hc⟩ := ho m hn
    let _ : Fact p.Prime := ⟨hp⟩
    exact no_opposite_of_modular_reflected_coprime p (2*m+1) hc

end OMA.R_OeisA69191_conjecture_1_R2_H1_R1

