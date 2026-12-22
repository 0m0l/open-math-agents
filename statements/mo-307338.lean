import Mathlib

/-!
# Higher dimensional scutoids?

Source: https://mathoverflow.net/questions/307338
Credit: @dr-jun

The question asks for a construction, preferably with an optimization property.
Use the vertex-truncated prism proposed in https://mathoverflow.net/a/307428.
This is a flat-faced combinatorial model, not a claim about optimal packing of
curved biological cells. The base is a pentagon times a cube. Its bottom
section loses the origin corner, while its top section retains the full base.
In dimension three the bottom clipping replaces one pentagon vertex by two.

We also characterize the unique least-area orthogonal corner cut at fixed
removed volume. For intercepts a_i the removed simplex has volume
(prod a_i)/D!. Its cut face has squared (D-1)-area times ((D-1)!)^2
equal to the sum of squared coordinate cofactors prod_{j != i} a_j:
these are the signed maximal minors, up to sign, of its edge matrix.
-/

namespace OMA.S_mo_307338

def base (n : ℕ) (x : Fin (n + 2) → ℝ) : Prop :=
  (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ x 0 + x 1 ≤ 3 / 2

def clipped (n : ℕ) (a : Fin (n + 3) → ℝ) (t : ℝ) (x : Fin (n + 2) → ℝ) : Prop :=
  base n x ∧ 0 ≤ t ∧ t ≤ 1 ∧
    1 ≤ t / a (Fin.last (n + 2)) + ∑ i, x i / a i.castSucc

noncomputable def areaSq {D : ℕ} (a : Fin D → ℝ) : ℝ :=
  ∑ i, (∏ j ∈ Finset.univ.erase i, a j) ^ 2

theorem main : ∀ (n : ℕ) (a : Fin (n + 3) → ℝ), (∀ i, 0 < a i ∧ a i < 1) →
    ∀ (r : ℝ), 0 < r → r < 1 → (∏ i, a i) = r ^ (n + 3) →
    (∀ x, clipped n a 0 x ↔ base n x ∧ 1 ≤ ∑ i, x i / a i.castSucc) ∧
    (∀ x, clipped n a 1 x ↔ base n x) ∧
    (¬ clipped n a 0 0) ∧ clipped n a 1 0 ∧
    areaSq (fun _ : Fin (n + 3) => r) ≤ areaSq a ∧
    (areaSq (fun _ : Fin (n + 3) => r) = areaSq a ↔ ∀ i, a i = r) := by
  sorry

end OMA.S_mo_307338
