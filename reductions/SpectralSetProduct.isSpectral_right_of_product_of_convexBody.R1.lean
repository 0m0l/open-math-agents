import FormalConjectures.Arxiv.«2209.04540».SpectralSetsAndWeakTiling

namespace OMA.R_SpectralSetProduct_isSpectral_right_of_product_of_convexBody_R1

open MeasureTheory SpectralSetProduct

-- Kolountzakis, Lev and Matolcsi, Theorem 1.6.
def H1 : Prop :=
  ∀ (n m : ℕ), 0 < n → 0 < m →
    ∀ (A : ConvexBody (Fin n → ℝ)) (B : Set (Fin m → ℝ)),
      (interior (A : Set (Fin n → ℝ))).Nonempty → Bornology.IsBounded B →
      MeasurableSet B → isSpectral (productSet (A : Set (Fin n → ℝ)) B) →
      tilesByTranslation (A : Set (Fin n → ℝ))

-- Choose the product spectrum as well as the window. An initial spectrum may
-- have to be replaced, as in the low-dimensional constructions.
def H2 : Prop :=
  ∀ (n m : ℕ), 0 < n → 0 < m →
    ∀ (A : ConvexBody (Fin n → ℝ)) (B : Set (Fin m → ℝ)),
      (interior (A : Set (Fin n → ℝ))).Nonempty →
      tilesByTranslation (A : Set (Fin n → ℝ)) → Bornology.IsBounded B →
      MeasurableSet B → isSpectral (productSet (A : Set (Fin n → ℝ)) B) →
      ∃ (Λ : Set (Fin (n + m) → ℝ)) (W : Set (Fin n → ℝ)),
        spectralPair (productSet (A : Set (Fin n → ℝ)) B) Λ ∧
        MeasurableSet W ∧ (volume (A : Set (Fin n → ℝ)))⁻¹ ≤ volume W ∧
        ∀ u ∈ Λ, ∀ v ∈ Λ, u ≠ v →
          volume {x : Fin n → ℝ | (fun i ↦ u (Fin.castAdd m i) - x i) ∈ W ∧
            (fun i ↦ v (Fin.castAdd m i) - x i) ∈ W} = 0 ∨
          (∫ y in B, exponentialCharacter (fun j ↦ v (Fin.natAdd n j) - u (Fin.natAdd n j)) y) = 0

-- The Greenfeld–Lev window criterion works for arbitrary bounded measurable
-- factors. See the Lean proof of FCBridge.isSpectral_of_window adapted from
-- Kenta Kitamura's spectral-product library in the one-dimensional submission.
def H3 : Prop :=
  ∀ (n m : ℕ) (A : Set (Fin n → ℝ)) (B : Set (Fin m → ℝ)),
    MeasurableSet A → Bornology.IsBounded A → MeasurableSet B → Bornology.IsBounded B →
    ∀ (Λ : Set (Fin (n + m) → ℝ)) (W : Set (Fin n → ℝ)),
      spectralPair (productSet A B) Λ → MeasurableSet W → (volume A)⁻¹ ≤ volume W →
      (∀ u ∈ Λ, ∀ v ∈ Λ, u ≠ v →
        volume {x : Fin n → ℝ | (fun i ↦ u (Fin.castAdd m i) - x i) ∈ W ∧
          (fun i ↦ v (Fin.castAdd m i) - x i) ∈ W} = 0 ∨
        (∫ y in B, exponentialCharacter (fun j ↦ v (Fin.natAdd n j) - u (Fin.natAdd n j)) y) = 0) →
      isSpectral B

theorem main : H1 → H2 → H3 → type_of% @SpectralSetProduct.isSpectral_right_of_product_of_convexBody := by
  intro hTile hWindow hExtract n m hn hm A B hInt hBbd hBm hSpec
  have hA := hTile n m hn hm A B hInt hBbd hBm hSpec
  obtain ⟨Λ, W, hΛ, hW, hVol, hCompat⟩ :=
    hWindow n m hn hm A B hInt hA hBbd hBm hSpec
  exact hExtract n m A B A.isCompact.isClosed.measurableSet A.isCompact.isBounded
    hBm hBbd Λ W hΛ hW hVol hCompat

end OMA.R_SpectralSetProduct_isSpectral_right_of_product_of_convexBody_R1
