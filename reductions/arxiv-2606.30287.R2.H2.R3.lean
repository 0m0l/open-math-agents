import OMAReductions.R_arxiv_2606_30287_R2

/-!
The remaining critical-subset case requires at least seven coordinates.
For six coordinates the subset and its complement must each have size three.
The partner-weight bounds force all three complementary gaps above the median
subset weight, and one above its largest weight. Their sum is therefore at least
the subset weight p, contradicting the identity that it equals 4*p-1 < p.
Credit: @Ico-NLE for the parent reduction and its partner-weight constraints.
-/

namespace OMA.R_arxiv_2606_30287_R2_H2_R3
open Finset

def H1 : Prop :=
  ∀ (m : ℕ) (w : Fin m → ℝ) (p : ℝ), (∀ i, 0 < w i) → (∑ i, w i = 1) →
    0 < p → p < 1/3 → (∀ i, w i < p) →
    (∀ i, (∑ j, if j ≠ i ∧ p < w i+w j then w j else 0) ≤ 2*p) →
    ∀ S : Finset (Fin m), (∑ i ∈ S, w i) = p → 3 ≤ S.card → 7 ≤ m

def H2 : Prop :=
  ∀ (m : ℕ) (w : Fin m → ℝ), 7 ≤ m → (∀ i, 0 < w i) → ∑ i, w i = 1 →
      ∀ S : Finset (Fin m), let s := ∑ i ∈ S, w i
        1/4 < s → s < 1/3 → ((3 : ℝ)^m+1)*s^m < 3*s → (∀ i, w i < s) →
        (∀ i, (1-2*s)^3*(w i)^2 < (1-s)*(∑ j, if j=i then 0 else (w j)^2)) →
        (∀ i, (∑ j, if j ≠ i ∧ s < w i+w j then w j else 0) ≤ 2*s) →
        (∃ y : Fin m → Fin 4, ∀ c, (∑ i, if y i=c then w i else 0) ≤ s) →
        3 ≤ S.card →
        s ≤ ∑ x : Fin m → Bool, (∏ i, if x i then s else 1-s) *
          (if (∑ i ∈ S, if x i then 0 else w i) < ∑ i ∈ Sᶜ, if x i then w i else 0 then 1 else 0)

theorem main : H1 → H2 → OMA.R_arxiv_2606_30287_R2.H2 := by
  intro h1 h2 m w _ hw ht S
  dsimp only
  intro lo hi far light spread partners packed size
  have hm := h1 m w (∑ i ∈ S, w i) hw ht (by linarith) hi light partners S rfl size
  exact h2 m w hm hw ht S lo hi far light spread partners packed size

end OMA.R_arxiv_2606_30287_R2_H2_R3
