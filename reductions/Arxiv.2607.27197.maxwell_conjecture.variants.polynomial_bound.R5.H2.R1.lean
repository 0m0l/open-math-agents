import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R5

/-!
Separate a local count into tight-ball multiplicity, separated radial scales,
and a geometric pigeonhole estimate.
-/

namespace OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R5_H2_R1
open Arxiv.«2607.27197»

/-- A geometric grouping by nearest site, direction, and radial gap. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ (n : ℕ), 0 < n → ∀ (a : Fin n → EuclideanSpace ℝ (Fin 3))
    (S : Set (EuclideanSpace ℝ (Fin 3))), S.Finite → S ⊆ (Set.range a)ᶜ →
    ∀ A B : ℕ,
    (∀ x ∈ S, ∀ j, (∀ k, dist x (a j) ≤ dist x (a k)) →
      (S ∩ Metric.ball x ((3 / 4 : ℝ) * dist x (a j))).encard ≤ A) →
    (∀ j, ∀ T : Set (EuclideanSpace ℝ (Fin 3)), T.Finite → T ⊆ S →
      (∀ x ∈ T, ∀ k, dist x (a j) ≤ dist x (a k)) →
      (∀ x ∈ T, ∀ y ∈ T, x ≠ y →
        2 * dist x (a j) ≤ dist y (a j) ∨ 2 * dist y (a j) ≤ dist x (a j)) →
      (∀ x ∈ T, ∀ y ∈ T, ∀ k,
        ¬ (dist x (a j) < dist (a j) (a k) ∧ dist (a j) (a k) < dist y (a j))) →
      T.encard ≤ B) →
    S.encard ≤ (K * n^2 * A * (B + 1) : ℕ)

/-- Bound equilibria in a ball of radius three quarters of the nearest-site distance. -/
def H2 : Prop :=
  ∃ C d : ℕ, ∀ (n : ℕ), 0 < n → ∀ (q : Fin n → ℝ)
    (a : Fin n → EuclideanSpace ℝ (Fin 3)),
    Function.Injective a → (∀ j, q j ≠ 0) →
    (∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x) →
    ∀ x ∈ equilibria q a, ∀ j, (∀ k, dist x (a j) ≤ dist x (a k)) →
    (equilibria q a ∩ Metric.ball x ((3 / 4 : ℝ) * dist x (a j))).encard ≤ (C * n^d : ℕ)

/-- Bound separated occupied radii in a single pole-free radial gap. -/
def H3 : Prop :=
  ∃ C d : ℕ, ∀ (n : ℕ), 0 < n → ∀ (q : Fin n → ℝ)
    (a : Fin n → EuclideanSpace ℝ (Fin 3)),
    Function.Injective a → (∀ j, q j ≠ 0) →
    (∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x) →
    ∀ j, ∀ T : Set (EuclideanSpace ℝ (Fin 3)), T.Finite → T ⊆ equilibria q a →
      (∀ x ∈ T, ∀ k, dist x (a j) ≤ dist x (a k)) →
      (∀ x ∈ T, ∀ y ∈ T, x ≠ y →
        2 * dist x (a j) ≤ dist y (a j) ∨ 2 * dist y (a j) ≤ dist x (a j)) →
      (∀ x ∈ T, ∀ y ∈ T, ∀ k,
        ¬ (dist x (a j) < dist (a j) (a k) ∧ dist (a j) (a k) < dist y (a j))) →
      T.encard ≤ (C * n^d : ℕ)

theorem main : H1 → H2 → H3 →
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R5.H2 := by
  intro hgeom htight hscale
  obtain ⟨K, hgeom⟩ := hgeom
  obtain ⟨C, d, htight⟩ := htight
  obtain ⟨D, e, hscale⟩ := hscale
  refine ⟨K * C * (D + 1), 2 + d + e, ?_⟩
  intro n hn q a ha hq hnd c r hc hr hclear
  by_contra! hlarge
  have hs : ((K * C * (D + 1) * n ^ (2 + d + e) + 1 : ℕ) : ℕ∞) ≤
      (equilibria q a ∩ Metric.ball c r).encard := by
    exact_mod_cast ENat.natCast_add_one_le_iff.mpr hlarge
  obtain ⟨S, hS, hcard⟩ := Set.exists_subset_encard_eq hs
  have hfin := Set.finite_of_encard_le_coe hcard.le
  have hseq : S ⊆ equilibria q a := fun x hx => (hS hx).1
  have hnonsite : S ⊆ (Set.range a)ᶜ := fun x hx => (hseq hx).1
  have hA : ∀ x ∈ S, ∀ j, (∀ k, dist x (a j) ≤ dist x (a k)) →
      (S ∩ Metric.ball x ((3 / 4 : ℝ) * dist x (a j))).encard ≤ (C * n^d : ℕ) := by
    intro x hx j hj
    refine (Set.encard_le_encard ?_).trans (htight n hn q a ha hq hnd x (hseq hx) j hj)
    intro y hy
    exact ⟨hseq hy.1, hy.2⟩
  have hB : ∀ j, ∀ T : Set (EuclideanSpace ℝ (Fin 3)), T.Finite → T ⊆ S →
      (∀ x ∈ T, ∀ k, dist x (a j) ≤ dist x (a k)) →
      (∀ x ∈ T, ∀ y ∈ T, x ≠ y →
        2 * dist x (a j) ≤ dist y (a j) ∨ 2 * dist y (a j) ≤ dist x (a j)) →
      (∀ x ∈ T, ∀ y ∈ T, ∀ k,
        ¬ (dist x (a j) < dist (a j) (a k) ∧ dist (a j) (a k) < dist y (a j))) →
      T.encard ≤ (D * n^e : ℕ) := by
    intro j T hT hTS hnear hsep hgap
    exact hscale n hn q a ha hq hnd j T hT (hTS.trans hseq) hnear hsep hgap
  have hsample := hgeom n hn a S hfin hnonsite (C * n^d) (D * n^e) hA hB
  have hpow : 1 ≤ n^e := Nat.one_le_pow e n hn
  have hfactor : D * n^e + 1 ≤ (D + 1) * n^e := by nlinarith
  have hbound : K * n^2 * (C * n^d) * (D * n^e + 1) ≤
      K * C * (D + 1) * n^(2+d+e) := by
    calc
      _ ≤ K * n^2 * (C * n^d) * ((D + 1) * n^e) := Nat.mul_le_mul_left _ hfactor
      _ = _ := by rw [pow_add, pow_add]; ring
  have htotal : S.encard ≤ ((K * C * (D + 1) * n^(2+d+e) : ℕ) : ℕ∞) :=
    hsample.trans (by exact_mod_cast hbound)
  rw [hcard] at htotal
  exact (Nat.not_succ_le_self _) (by exact_mod_cast htotal)

end OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R5_H2_R1
