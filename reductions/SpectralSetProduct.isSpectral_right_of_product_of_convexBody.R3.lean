import FormalConjectures.Arxiv.«2209.04540».SpectralSetsAndWeakTiling

-- Reduction SpectralSetProduct.isSpectral_right_of_product_of_convexBody.R3
-- Credit: @TheBeems
-- Source: Kolountzakis, Lev and Matolcsi, Spectral sets and weak tiling,
-- arXiv:2209.04540, Problem 7.2.

/-! Strong induction removes convex factors that decompose into smaller convex bodies. -/

namespace OMA.R_SpectralSetProduct_isSpectral_right_of_product_of_convexBody_R3

open MeasureTheory SpectralSetProduct

private lemma measurable_product {n m : ℕ} {A : Set (Fin n → ℝ)} {B : Set (Fin m → ℝ)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) : MeasurableSet (productSet A B) := by
  exact (hA.preimage (measurable_pi_lambda _ fun i => measurable_pi_apply (Fin.castAdd m i))).inter
    (hB.preimage (measurable_pi_lambda _ fun j => measurable_pi_apply (Fin.natAdd n j)))

private lemma bounded_product {n m : ℕ} {A : Set (Fin n → ℝ)} {B : Set (Fin m → ℝ)}
    (hA : Bornology.IsBounded A) (hB : Bornology.IsBounded B) :
    Bornology.IsBounded (productSet A B) := by
  obtain ⟨r, hr⟩ := hA.subset_closedBall (0 : Fin n → ℝ)
  obtain ⟨s, hs⟩ := hB.subset_closedBall (0 : Fin m → ℝ)
  let R := max 0 (max r s)
  refine (Metric.isBounded_closedBall (x := (0 : Fin (n + m) → ℝ)) (r := R)).subset ?_
  intro x hx
  change (fun i => x (Fin.castAdd m i)) ∈ A ∧ (fun j => x (Fin.natAdd n j)) ∈ B at hx
  have hl : ‖fun i : Fin n => x (Fin.castAdd m i)‖ ≤ r := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hr hx.1
  have hh : ‖fun j : Fin m => x (Fin.natAdd n j)‖ ≤ s := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hs hx.2
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_max_left 0 (max r s))]
  exact Fin.addCases
    (fun i => (norm_le_pi_norm _ i).trans (hl.trans ((le_max_left r s).trans (le_max_right _ _))))
    (fun j => (norm_le_pi_norm _ j).trans (hh.trans ((le_max_right r s).trans (le_max_right _ _))))

private lemma spectral_cast {n m : ℕ} (e : n = m) (A : Set (Fin n → ℝ))
    (hA : isSpectral A) :
    isSpectral {x : Fin m → ℝ | (fun i : Fin n => x (Fin.cast e i)) ∈ A} := by
  subst m
  change isSpectral A
  exact hA

private lemma spectral_assoc {n m k : ℕ} (A : Set (Fin n → ℝ)) (B : Set (Fin m → ℝ))
    (C : Set (Fin k → ℝ)) (h : isSpectral (productSet (productSet A B) C)) :
    isSpectral (productSet A (productSet B C)) := by
  let e := Nat.add_assoc n m k
  have hl (i : Fin n) : Fin.cast e (Fin.castAdd k (Fin.castAdd m i)) = Fin.castAdd (m + k) i := by
    apply Fin.ext
    rfl
  have hm (j : Fin m) : Fin.cast e (Fin.castAdd k (Fin.natAdd n j)) =
      Fin.natAdd n (Fin.castAdd k j) := by
    apply Fin.ext
    rfl
  have hr (j : Fin k) : Fin.cast e (Fin.natAdd (n + m) j) = Fin.natAdd n (Fin.natAdd m j) := by
    apply Fin.ext
    simp [Nat.add_assoc]
  have hset : {x : Fin (n + (m + k)) → ℝ |
      (fun i : Fin (n + m + k) => x (Fin.cast e i)) ∈ productSet (productSet A B) C} =
      productSet A (productSet B C) := by
    ext x
    simp only [productSet, Set.mem_setOf_eq, hl, hm, hr, and_assoc]
  rw [← hset]
  exact spectral_cast e _ h

/-- Spectrality is preserved by an invertible linear change in the left factor. -/
def H1 : Prop :=
  ∀ (n k m : ℕ) (e : (Fin n → ℝ) ≃L[ℝ] (Fin k → ℝ))
    (A : Set (Fin n → ℝ)) (B : Set (Fin m → ℝ)), MeasurableSet A → MeasurableSet B →
    isSpectral (productSet A B) → isSpectral (productSet (e '' A) B)

/-- The established one-, two-, and three-dimensional cases for the convex factor. -/
def H2 : Prop :=
  ∀ n m : ℕ, 0 < n → n ≤ 3 → 0 < m → spectralProductImpliesRightSpectral n m

/-- In dimension at least four, only convex factors without a nontrivial product
decomposition after an invertible linear change are needed. -/
def H3 : Prop :=
  ∀ (n m : ℕ), 4 ≤ n → 0 < m →
    ∀ (A : ConvexBody (Fin n → ℝ)) (B : Set (Fin m → ℝ)),
      (interior (A : Set (Fin n → ℝ))).Nonempty → Bornology.IsBounded B → MeasurableSet B →
      (¬ ∃ (k l : ℕ) (e : (Fin n → ℝ) ≃L[ℝ] (Fin (k + l) → ℝ))
        (K : ConvexBody (Fin k → ℝ)) (L : ConvexBody (Fin l → ℝ)),
        0 < k ∧ 0 < l ∧ k + l = n ∧
        (interior (K : Set (Fin k → ℝ))).Nonempty ∧ (interior (L : Set (Fin l → ℝ))).Nonempty ∧
        e '' (A : Set (Fin n → ℝ)) = productSet (K : Set (Fin k → ℝ)) (L : Set (Fin l → ℝ))) →
      isSpectral (productSet (A : Set (Fin n → ℝ)) B) → isSpectral B

theorem main : H1 → H2 → H3 → type_of% @SpectralSetProduct.isSpectral_right_of_product_of_convexBody := by
  intro hlinear hsmall hprimitive n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro m hn hm
    by_cases hdim : n ≤ 3
    · exact hsmall n m hn hdim hm
    intro A B hInt hBbd hBm hSpec
    by_cases hsplit : ∃ (k l : ℕ) (e : (Fin n → ℝ) ≃L[ℝ] (Fin (k + l) → ℝ))
        (K : ConvexBody (Fin k → ℝ)) (L : ConvexBody (Fin l → ℝ)),
        0 < k ∧ 0 < l ∧ k + l = n ∧
        (interior (K : Set (Fin k → ℝ))).Nonempty ∧ (interior (L : Set (Fin l → ℝ))).Nonempty ∧
        e '' (A : Set (Fin n → ℝ)) = productSet (K : Set (Fin k → ℝ)) (L : Set (Fin l → ℝ))
    · obtain ⟨k, l, e, K, L, hk, hl, hkl, hK, hL, heq⟩ := hsplit
      have hSpec' := hlinear n (k + l) m e A B A.isCompact.isClosed.measurableSet hBm hSpec
      rw [heq] at hSpec'
      have htail : isSpectral (productSet (L : Set (Fin l → ℝ)) B) :=
        ih k (by omega) (l + m) hk (by omega) K _ hK
          (bounded_product L.isCompact.isBounded hBbd)
          (measurable_product L.isCompact.isClosed.measurableSet hBm)
          (spectral_assoc (K : Set (Fin k → ℝ)) (L : Set (Fin l → ℝ)) B hSpec')
      exact ih l (by omega) m hl hm L B hL hBbd hBm htail
    · exact hprimitive n m (by omega) hm A B hInt hBbd hBm hsplit hSpec

end OMA.R_SpectralSetProduct_isSpectral_right_of_product_of_convexBody_R3
