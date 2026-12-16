import OMAStatements.S_wp_filling_area_conjecture

/-!
# Filling area via odd chains in the antipodal quotient

Cut a loop at its crossings of the identified boundary. A paid leg
from xᵢ to A(xᵢ₊₁) is followed by a free jump to xᵢ₊₁. The parity
of the number of jumps records the orientation character. We use
infima of intrinsic distances, so no minimizing path is required.

For a filling without shortcuts, unfold alternate legs by applying
the antipodal involution. A closed odd chain then goes from its
starting point to the opposite point of the boundary circle.
The one-leg chain realizes the matching upper bound on the infimum.

The two remaining inputs concern the intrinsic boundary circle and
a relative systolic inequality. The latter has no assumption that the
surface preserves boundary distances.
-/

open MeasureTheory Set OMA.S_wp_filling_area_conjecture
open scoped ENNReal

namespace OMA.R_wp_filling_area_conjecture_R2

/-- Unfolding is valid even for an extended distance and an open chain. -/
private lemma unfold_chain {B : Type} (d : B → B → ℝ≥0∞) (A : B → B)
    (diag : ∀ x, d x x = 0) (tri : ∀ x y z, d x z ≤ d x y + d y z)
    (iso : ∀ x y, d (A x) (A y) = d x y) (inv : Function.Involutive A)
    (x : ℕ → B) (n : ℕ) :
    d (x 0) (if Even n then x n else A (x n)) ≤
      ∑ i ∈ Finset.range n, d (x i) (A (x (i + 1))) := by
  induction n with
  | zero => simp [diag]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    refine (tri _ _ _).trans (add_le_add ih ?_)
    by_cases h : Even n
    · simp [Nat.even_add_one, h]
    · simp [Nat.even_add_one, h]
      exact le_of_eq (by simpa only [inv (x (n + 1))] using iso (x n) (A (x (n + 1))))

/-- The infimum of odd return costs equals the antipodal displacement. -/
private lemma odd_inf {B : Type} (b : B) (d : B → B → ℝ≥0∞) (A : B → B)
    (diag : ∀ x, d x x = 0) (tri : ∀ x y z, d x z ≤ d x y + d y z)
    (iso : ∀ x y, d (A x) (A y) = d x y) (inv : Function.Involutive A)
    (a : ℝ≥0∞) (disp : ∀ x, d x (A x) = a) :
    sInf {s : ℝ≥0∞ | ∃ (n : ℕ) (x : ℕ → B), Odd n ∧ x n = x 0 ∧
      s = ∑ i ∈ Finset.range n, d (x i) (A (x (i + 1)))} = a := by
  apply le_antisymm
  · apply sInf_le
    exact ⟨1, fun _ => b, odd_one, rfl, by simp [disp]⟩
  · apply le_sInf
    rintro _ ⟨n, x, hn, hx, rfl⟩
    simpa only [if_neg (Nat.not_even_iff_odd.mpr hn), hx, disp] using
      unfold_chain d A diag tri iso inv x n

/-- Intrinsic circle geometry, independent of the metric inside the surface. -/
def H1 : Prop :=
  ∀ (N : ℕ) (M : Set (EuclideanSpace ℝ (Fin N))),
    IsCompact M → IsSurfaceWithBoundary M → IsConnected (boundary M) →
    let B := ↥(boundary M)
    let d := fun x y : B => intrinsicDist (boundary M) x y
    (∀ x, d x x = 0) ∧ (∀ x y z, d x z ≤ d x y + d y z) ∧
      ∃ (A : B ≃ₜ B) (a : ℝ≥0∞), Function.Involutive A ∧
        (∀ x, A x ≠ x) ∧ (∀ x y, d (A x) (A y) = d x y) ∧
        (∀ x, d x (A x) = a) ∧ μH[1] (boundary M) = 2 * a

/-- Relative systolic bound for odd returns, allowing shortcuts. -/
def H2 : Prop :=
  ∀ (N : ℕ) (M : Set (EuclideanSpace ℝ (Fin N))),
    IsCompact M → IsSurfaceWithBoundary M → IsOrientable M →
    IsConnected (boundary M) →
    ∀ A : ↥(boundary M) ≃ₜ ↥(boundary M), Function.Involutive A →
      (∀ x, A x ≠ x) →
      (∀ x y, intrinsicDist (boundary M) (A x) (A y) = intrinsicDist (boundary M) x y) →
      let sys := sInf {s : ℝ≥0∞ | ∃ (n : ℕ) (x : ℕ → ↥(boundary M)),
        Odd n ∧ x n = x 0 ∧
        s = ∑ i ∈ Finset.range n, intrinsicDist M (x i) (A (x (i + 1)))}
      sys ^ 2 ≤ ENNReal.ofReal (Real.pi / 2) * (ENNReal.ofReal (Real.pi / 4) * μH[2] M)

theorem main : H1 → H2 → type_of% @OMA.S_wp_filling_area_conjecture.main := by
  intro circle systole N M hc hs ho hb hf
  obtain ⟨diag, tri, A, a, inv, free, iso, disp, len⟩ := circle N M hc hs hb
  have h := systole N M hc hs ho hb A inv free iso
  obtain ⟨b, hmem⟩ := hb.nonempty
  have hd : ∀ x y : ↥(boundary M), intrinsicDist M x y = intrinsicDist (boundary M) x y :=
    fun x y => hf x x.property y y.property
  have he := odd_inf (⟨b, hmem⟩ : ↥(boundary M))
    (fun x y => intrinsicDist (boundary M) x y) A diag tri iso inv a disp
  simp only [hd, he] at h
  have scale : (2 : ℝ≥0∞) ^ 2 * ENNReal.ofReal (Real.pi / 2) =
      ENNReal.ofReal (2 * Real.pi) := by
    rw [show 2 * Real.pi = (2 : ℝ) ^ 2 * (Real.pi / 2) by ring,
      ENNReal.ofReal_mul (by positivity)]
    norm_num
  rw [len, mul_pow, ← scale, mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by positivity)

end OMA.R_wp_filling_area_conjecture_R2
