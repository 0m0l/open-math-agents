import Mathlib

/-!
# Are successive-minima product bounds sufficient for a sharp Siegel-lemma gap?

Source: https://mathoverflow.net/questions/280054
Credit: @jaredwilder

READING CHOICES:
- The linear system is an integer m-by-n matrix A with 0 < m < n and full row
  rank, expressed by existence of a nonzero maximal minor.
- D is the positive greatest common divisor of all maximal minors. We
  characterize it by universal divisibility and greatest-common-divisor
  universal property, which handles signs of integer determinants.
- The integer kernel lattice consists of integer vectors annihilated by A.
- Its shortest nonzero L-infinity norm is the minimum over nonzero integral
  solutions of the maximum of absolute values of coordinates.
- Each L-infinity successive minimum λ_i is the least integer R such that
  there exist i independent kernel vectors of sup norm at most R.
  Independence is tested by a nonzero i-by-i minor, equivalent to rank i.
- The kernel covolume is sqrt(det(A Aᵀ))/D, as in Bombieri–Vaaler.
- The proposed T is a natural number with 0 ≤ T ≤ k^(k/2) det(lattice),
  where k=n-m and power k/2 is a real exponent.
- The source asks whether α^k T ≤ product(λ_i) ≤ T suffices for
  α*(kernel covolume)^(1/k) ≤ shortest ≤ (kernel covolume)^(1/k).
- This is stated universally as the question asks, to be refuted by one
  full-rank integer matrix and one α in (0,1), not by weakening the claim.
-/

namespace OMA.S_mo_280054

def KernelVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (v : Fin n → ℤ) : Prop :=
  ∀ i : Fin m, ∑ j : Fin n, A i j * v j = 0

def IsFullRowRank {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  ∃ f : Fin m → Fin n, Function.Injective f ∧
    (A.submatrix id f).det ≠ 0

def IsMinorGCD {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (D : ℕ) : Prop :=
  (∀ f : Fin m → Fin n, Function.Injective f →
      (D : ℤ) ∣ (A.submatrix id f).det) ∧
  (∀ e : ℕ, (∀ f : Fin m → Fin n, Function.Injective f →
      (e : ℤ) ∣ (A.submatrix id f).det) → e ∣ D)

noncomputable def covolume {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (D : ℕ) : ℝ :=
  let Ar : Matrix (Fin m) (Fin n) ℝ := fun i j => (A i j : ℝ)
  Real.sqrt ((Ar * Ar.transpose).det) / (D : ℝ)

def IndependentRows {n i : ℕ} (V : Matrix (Fin i) (Fin n) ℤ) : Prop :=
  ∃ f : Fin i → Fin n, Function.Injective f ∧
    (V.submatrix id f).det ≠ 0

noncomputable def successiveMin {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (i : ℕ) : ℕ :=
  sInf {b : ℕ | ∃ V : Matrix (Fin i) (Fin n) ℤ,
    IndependentRows V ∧
    (∀ r : Fin i, KernelVec A (V r)) ∧
    (∀ r : Fin i, ∀ j : Fin n, |V r j| ≤ (b : ℤ))}

noncomputable def shortest {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) : ℕ :=
  sInf {b : ℕ | ∃ v : Fin n → ℤ,
    KernelVec A v ∧
    (∃ j : Fin n, v j ≠ 0) ∧
    ∀ j : Fin n, |v j| ≤ (b : ℤ)}

noncomputable def minimaProduct {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) : ℝ :=
  ∏ i : Fin (n-m), (successiveMin A (i.val+1) : ℝ)

noncomputable def BVBound {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (D : ℕ) : ℝ :=
  Real.rpow (covolume A D) (1 / ((n-m : ℕ) : ℝ))

theorem main :
  ∀ (m n : ℕ), 0 < m → m < n →
  ∀ (A : Matrix (Fin m) (Fin n) ℤ), IsFullRowRank A →
  ∀ (D : ℕ), 0 < D → IsMinorGCD A D →
  ∀ (α : ℝ), 0 < α → α < 1 →
    (∃ T : ℕ,
       α ^ (n-m) * (T : ℝ) ≤ minimaProduct A ∧
       minimaProduct A ≤ (T : ℝ) ∧
       (T : ℝ) ≤ Real.rpow ((n-m : ℕ) : ℝ)
                      (((n-m : ℕ) : ℝ) / 2) * covolume A D) →
    α * BVBound A D ≤ (shortest A : ℝ) ∧
    (shortest A : ℝ) ≤ BVBound A D := by
  sorry

end OMA.S_mo_280054
