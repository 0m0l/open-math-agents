import OMAReductions.R_Erdos101_erdos_101_R20_H2_R2_H2_R1

-- Reduction Erdos101.erdos_101.R20.H2.R2.H2.R1.H2.R1 of step Erdos101.erdos_101.R20.H2.R2.H2.R1.H2
-- Credit: @TheBarLab

/-!
# Projective Two-Center Grid-Chart Transfer for Conic-Free Interpolation Configurations (`R20.H2.R2.H2.R1.H2.R1`)

We reduce `OMA.R_Erdos101_erdos_101_R20_H2_R2_H2_R1.H2` by sending the two heavy pencil centers
`(u, v)` to infinity via the projective-to-affine chart (`H1`), mapping `(U, T, B)` to an affine
3-row/3-column grid-core configuration `(P, T', L)` with vertical/horizontal cap `≤ 3`, affine cap `≤ 4`,
`min (θ / 8) (ρ / 2) * |P| ≤ |T'|`, and `min (θ / 8) (ρ / 2) * |P|² ≤ |L|` (`H2`).
-/

namespace OMA.R_Erdos101_erdos_101_R20_H2_R2_H2_R1_H2_R1

open EuclideanGeometry
open scoped Classical BigOperators Finset

/-- Projective-to-affine two-center chart theorem sending distinct centers `u, v ∈ S` to infinity. -/
def H1 : Prop :=
  ∀ S T : Finset ℝ², ∀ u v : ℝ²,
    NonCollinearFor 5 (S : Set ℝ²) →
    u ∈ S → v ∈ S → u ≠ v → T ⊆ S →
    (∀ x ∈ T, x ≠ u ∧ x ≠ v ∧
      line[ℝ, u, x] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, v, x] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, u, x] ≠ line[ℝ, v, x]) →
    ∃ P T' L : Finset (ℝ × ℝ),
      P.card ≤ S.card ∧
      S.card ≤ P.card + 4 ∧
      T' ⊆ P ∧
      T.card ≤ T'.card + 4 ∧
      (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤ L.card + 4 * S.card ∧
      (∀ a : ℝ, (P.filter (fun p => p.1 = a)).card ≤ 3) ∧
      (∀ b : ℝ, (P.filter (fun p => p.2 = b)).card ≤ 3) ∧
      (∀ l : ℝ × ℝ, (P.filter (fun p => p.2 = l.1 * p.1 + l.2)).card ≤ 4) ∧
      (∀ l ∈ L, (P.filter (fun p => p.2 = l.1 * p.1 + l.2)).card = 4) ∧
      (∀ p ∈ T',
        (P.filter (fun q => q.1 = p.1)).card = 3 ∧
        (P.filter (fun q => q.2 = p.2)).card = 3)

/-- Core: subquadratic sparsity of four-point non-vertical affine lines on five-free planar sets
with vertical/horizontal cap `≤ 3` and a linear 3-row/3-column grid core `T' ⊆ P`. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ,
    ∀ P T' L : Finset (ℝ × ℝ),
      N ≤ P.card → T' ⊆ P →
      η * (P.card : ℝ) ≤ (T'.card : ℝ) →
      (∀ a : ℝ, (P.filter (fun p => p.1 = a)).card ≤ 3) →
      (∀ b : ℝ, (P.filter (fun p => p.2 = b)).card ≤ 3) →
      (∀ l : ℝ × ℝ, (P.filter (fun p => p.2 = l.1 * p.1 + l.2)).card ≤ 4) →
      (∀ l ∈ L, (P.filter (fun p => p.2 = l.1 * p.1 + l.2)).card = 4) →
      (∀ p ∈ T',
        (P.filter (fun q => q.1 = p.1)).card = 3 ∧
        (P.filter (fun q => q.2 = p.2)).card = 3) →
      (L.card : ℝ) < η * (P.card : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R20_H2_R2_H2_R1.H2 := by
  intro hchart hcore θ ρ hθ _ hρ
  let η : ℝ := min (θ / 8) (ρ / 2)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hη_θ : η ≤ θ / 8 := min_le_left _ _
  have hη_ρ : η ≤ ρ / 2 := min_le_right _ _
  obtain ⟨N, hN⟩ := hcore η hη
  let M : ℕ := max (N + 4) (max (Nat.ceil (32 / θ) + 5) (Nat.ceil (8 / ρ) + 5))
  refine ⟨M, fun U T B u v hMU hNC hBeq hBcard _ _ _ hu hv huv hTU hTcard hTprop _ => ?_⟩
  obtain ⟨P, T', L, hPU, hUP4, hT'P, hTT'4, hLncard, hvcap, hhcap, hacap, hL4, hT'grid⟩ :=
    hchart U T u v hNC hu hv huv hTU hTprop
  have hNP : N ≤ P.card := by dsimp only [M] at hMU; omega
  have hBncard : (linesWithPointsFor 4 (U : Set ℝ²)).ncard = B.card := by
    have heq : linesWithPointsFor 4 (U : Set ℝ²) = (B : Set (AffineSubspace ℝ ℝ²)) := by
      ext l; exact (hBeq l).symm
    rw [heq, Set.ncard_coe_finset]
  rw [hBncard] at hLncard
  have hU_ge_ρ : 8 / ρ ≤ (U.card : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by dsimp only [M] at hMU; omega :
      Nat.ceil (8 / ρ) ≤ U.card))
  have hU_ge_θ : 32 / θ ≤ (U.card : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by dsimp only [M] at hMU; omega :
      Nat.ceil (32 / θ) ≤ U.card))
  have hT'_lo : η * (P.card : ℝ) ≤ (T'.card : ℝ) := by
    have h4le : (4 : ℝ) ≤ (ρ / 2) * (U.card : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hU_ge_ρ hρ.le
      rw [mul_div_cancel₀ _ hρ.ne'] at hm
      linarith
    have hTT'r : (T.card : ℝ) ≤ (T'.card : ℝ) + 4 := by exact_mod_cast hTT'4
    have hPUr : (P.card : ℝ) ≤ (U.card : ℝ) := Nat.cast_le.mpr hPU
    have h1 : η * (P.card : ℝ) ≤ (ρ / 2) * (U.card : ℝ) :=
      mul_le_mul hη_ρ hPUr (Nat.cast_nonneg _) (by positivity)
    linarith
  have hL_lt := hN P T' L hNP hT'P hT'_lo hvcap hhcap hacap hL4 hT'grid
  have hL_ge : η * (P.card : ℝ) ^ 2 ≤ (L.card : ℝ) := by
    have h4U_le : 4 * (U.card : ℝ) ≤ (θ / 8) * (U.card : ℝ) ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hU_ge_θ hθ.le
      rw [mul_div_cancel₀ _ hθ.ne'] at hm
      have hU_nn : (0 : ℝ) ≤ (U.card : ℝ) := Nat.cast_nonneg _
      have hm2 := mul_le_mul_of_nonneg_right hm hU_nn
      nlinarith
    have hLnr : (B.card : ℝ) ≤ (L.card : ℝ) + 4 * (U.card : ℝ) := by exact_mod_cast hLncard
    have hPUr : (P.card : ℝ) ≤ (U.card : ℝ) := Nat.cast_le.mpr hPU
    have hP2_le : (P.card : ℝ) ^ 2 ≤ (U.card : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hPUr 2
    have h1 : η * (P.card : ℝ) ^ 2 ≤ (θ / 8) * (U.card : ℝ) ^ 2 :=
      mul_le_mul hη_θ hP2_le (by positivity) (by positivity)
    linarith
  linarith

end OMA.R_Erdos101_erdos_101_R20_H2_R2_H2_R1_H2_R1
