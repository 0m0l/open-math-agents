import FormalConjectures.Arxiv.«2209.04540».SpectralSetsAndWeakTiling

/-!
Separate finite Fourier packing from a question about finite graphs of
frequencies. Two product rows conflict if their right frequencies coincide
or their right exponentials fail to be orthogonal. The weight inequality in
H3 is the dual characterization of a fractional coloring bound. Rows in a
chosen independent set need not lie in one horizontal window.

H1 uses finite sets in growing cubes, whose sides are R. A finite set itself
has zero asymptotic density. The compactness argument passes to translated
limits of the finite configurations. H2 is the lower density estimate for a
spectrum of the product. The geometric difficulty lies in H3.
-/
open MeasureTheory SpectralSetProduct
open scoped BigOperators

namespace OMA.R_SpectralSetProduct_isSpectral_right_of_product_of_convexBody_R2

/-- Finite orthogonal families with counts arbitrarily close to critical
density yield an exponential basis, possibly with different frequencies. -/
def H1 : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ (B : Set (Fin m → ℝ)), Bornology.IsBounded B →
    MeasurableSet B → 0 < volume.real B →
    (∀ k : ℕ, 0 < k → ∃ R : ℕ, k ≤ R ∧ ∃ D : Finset (Fin m → ℝ),
      (∀ u ∈ D, ∀ i, |u i| ≤ (R : ℝ)/2) ∧
      (∀ u ∈ D, ∀ v ∈ D, u ≠ v → (∫ z in B, exponentialCharacter (v-u) z) = 0) ∧
      (k : ℝ)^2 * volume.real B * (R : ℝ)^m ≤ ((k : ℝ)+1)^2 * D.card) →
      isSpectral B

/-- Lower spectral density supplies enough product rows in every sufficiently
large cube, for each fixed accuracy. -/
def H2 : Prop :=
  ∀ (n m : ℕ), 0 < n → 0 < m → ∀ (A : ConvexBody (Fin n → ℝ)) (B : Set (Fin m → ℝ)),
    (interior (A : Set (Fin n → ℝ))).Nonempty → Bornology.IsBounded B → MeasurableSet B →
    ∀ Λ, spectralPair (productSet (A : Set (Fin n → ℝ)) B) Λ →
    0 < volume.real (A : Set (Fin n → ℝ)) ∧ 0 < volume.real B ∧
    ∀ k : ℕ, 0 < k → ∃ T : ℕ, ∀ R : ℕ, T ≤ R → ∃ J : Finset (Fin (n+m) → ℝ),
      (∀ u ∈ J, u ∈ Λ ∧ ∀ i, |u i| ≤ (R : ℝ)/2) ∧
      (k : ℝ) * volume.real (A : Set (Fin n → ℝ)) * volume.real B * (R : ℝ)^(n+m)
        ≤ ((k : ℝ)+1) * J.card

/-- A spectrum can be chosen whose finite conflict graphs admit fractional
colorings using asymptotically at most the horizontal density times the
horizontal cube volume. Each finite weighting may choose its own class. -/
def H3 : Prop :=
  ∀ (n m : ℕ), 0 < n → 0 < m → ∀ (A : ConvexBody (Fin n → ℝ)) (B : Set (Fin m → ℝ)),
    (interior (A : Set (Fin n → ℝ))).Nonempty → Bornology.IsBounded B → MeasurableSet B →
    isSpectral (productSet (A : Set (Fin n → ℝ)) B) →
    ∃ Λ, spectralPair (productSet (A : Set (Fin n → ℝ)) B) Λ ∧
      ∀ k : ℕ, 0 < k → ∀ T : ℕ, ∃ R : ℕ, T ≤ R ∧
        ∀ J : Finset (Fin (n+m) → ℝ), (∀ u ∈ J, u ∈ Λ ∧ ∀ i, |u i| ≤ (R : ℝ)/2) →
        ∀ w : (Fin (n+m) → ℝ) → ℝ, (∀ u ∈ J, 0 ≤ w u) →
        let p := fun (u : Fin (n+m) → ℝ) (j : Fin m) => u (Fin.natAdd n j)
        ∃ S : Finset (Fin (n+m) → ℝ), S ⊆ J ∧ Set.InjOn p (↑S) ∧
          (∀ u ∈ S, ∀ v ∈ S, u ≠ v → (∫ z in B, exponentialCharacter (p v - p u) z) = 0) ∧
          (k : ℝ)*(∑ u ∈ J, w u) ≤
            (((k : ℝ)+1)*volume.real (A : Set (Fin n → ℝ))*(R : ℝ)^n)*(∑ u ∈ S, w u)

/-- Clearing the horizontal volume and the two approximation factors
leaves the required lower estimate for the vertical count. -/
theorem transfer_count {a b r k x y : ℝ} {n m : ℕ} (ha : 0 < a) (hr : 0 < r) (hk : 0 ≤ k)
    (hJ : k*a*b*r^(n+m) ≤ (k+1)*x) (hS : k*x ≤ ((k+1)*a*r^n)*y) :
    k^2*b*r^m ≤ (k+1)^2*y := by
  refine le_of_mul_le_mul_left (a := a*r^n) ?_ (mul_pos ha (pow_pos hr _))
  calc
    (a*r^n)*(k^2*b*r^m) = k*(k*a*b*r^(n+m)) := by rw [pow_add]; ring
    _ ≤ k*((k+1)*x) := mul_le_mul_of_nonneg_left hJ hk
    _ = (k+1)*(k*x) := by ring
    _ ≤ (k+1)*(((k+1)*a*r^n)*y) := mul_le_mul_of_nonneg_left hS (by linarith)
    _ = (a*r^n)*((k+1)^2*y) := by ring

theorem main : H1 → H2 → H3 → type_of% @SpectralSetProduct.isSpectral_right_of_product_of_convexBody := by
  classical
  intro h1 h2 h3 n m hn hm A B hA hBb hBm hΩ
  obtain ⟨Λ,hΛ,hcolor⟩ := h3 n m hn hm A B hA hBb hBm hΩ
  obtain ⟨ha,hb,hden⟩ := h2 n m hn hm A B hA hBb hBm Λ hΛ
  apply h1 m hm B hBb hBm hb
  intro k hk
  obtain ⟨T,hT⟩ := hden k hk
  obtain ⟨R,hR,hG⟩ := hcolor k hk (max k T)
  have hkR : k ≤ R := (le_max_left _ _).trans hR
  obtain ⟨J,hJ,hrow⟩ := hT R ((le_max_right _ _).trans hR)
  obtain ⟨S,hs,hp,hort,hweight⟩ := hG J hJ (fun _ => 1) (fun _ _ => zero_le_one)
  let p := fun (u : Fin (n+m) → ℝ) (j : Fin m) => u (Fin.natAdd n j)
  refine ⟨R,hkR,S.image p,?_,?_,?_⟩
  · intro q hq j
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hq
    exact (hJ u (hs hu)).2 (Fin.natAdd n j)
  · intro q hq t ht hne
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ht
    exact hort u hu v hv (fun e => hne (congrArg p e))
  · have hs' : (k : ℝ)*J.card ≤
        (((k : ℝ)+1)*volume.real (A : Set (Fin n → ℝ))*(R : ℝ)^n)*S.card := by
      simpa [nsmul_eq_mul] using hweight
    rw [Finset.card_image_of_injOn (show Set.InjOn p (↑S) from hp)]
    have hRpos : (0 : ℝ) < R := by exact_mod_cast (lt_of_lt_of_le hk hkR)
    exact transfer_count ha hRpos (Nat.cast_nonneg k) hrow hs'

end OMA.R_SpectralSetProduct_isSpectral_right_of_product_of_convexBody_R2
