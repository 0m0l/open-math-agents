import FormalConjectures.GreensOpenProblems.«68»

-- Credit: @bigdegenenergy
namespace OMA.R_Green68_green_68_variants_bounded_intersection_R2

open Green68 MvPolynomial

/-- Parabolic shear invariance gives an exact cover of degree at most `2 * k`,
with no lower bound on the prime. -/
def H1 : Prop :=
  ∀ (k p : ℕ) [Fact p.Prime], ∀ A : Finset (Fin 2 → ZMod p),
    MeetsLinesInAtMost k A →
    (∀ a ∈ A, ∀ t : ZMod p, ![a 0 + t, a 1 + 2 * t * a 0 + t ^ 2] ∈ A) →
    ∃ F : MvPolynomial (Fin 2) (ZMod p), F ≠ 0 ∧ F.totalDegree ≤ 2 * k ∧
      numOffCurve F A = 0

/-- The open remainder: the uniform approximate cover for sets that fail
parabolic shear invariance. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ d : ℕ, ∀ ε : ℝ, 0 < ε → ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
    ∀ A : Finset (Fin 2 → ZMod p), MeetsLinesInAtMost k A →
      (¬ (∀ a ∈ A, ∀ t : ZMod p, ![a 0 + t, a 1 + 2 * t * a 0 + t ^ 2] ∈ A)) →
      ∃ F : MvPolynomial (Fin 2) (ZMod p), F ≠ 0 ∧ F.totalDegree ≤ d ∧
        (numOffCurve F A : ℝ) ≤ ε * p

/-- Each shear orbit has a representative on the vertical axis. There are at most
`k` such representatives, and each contributes one quadratic factor. -/
theorem shear_case : H1 := by
  classical
  intro k p hp A hlines hshear
  let B := A.filter (fun a => a 0 = 0)
  have hcol : Collinear (ZMod p) (B : Set (Fin 2 → ZMod p)) := by
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨(0 : Fin 2 → ZMod p), ![0, 1], ?_⟩
    intro a ha
    have ha0 : a 0 = 0 := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
    refine ⟨a 1, ?_⟩
    funext i
    fin_cases i <;> simp [ha0, vadd_eq_add, Pi.smul_apply]
  have hB : B.card ≤ k := by
    by_contra! h
    obtain ⟨s, hs, hcard⟩ := Finset.exists_subset_card_eq (show k + 1 ≤ B.card by omega)
    exact hlines s (hs.trans (Finset.filter_subset _ _)) hcard
      (hcol.subset (Finset.coe_subset.mpr hs))
  let Q : (Fin 2 → ZMod p) → MvPolynomial (Fin 2) (ZMod p) :=
    fun b => X 1 - X 0 ^ 2 - C (b 1)
  have hQ (b : Fin 2 → ZMod p) : (Q b).totalDegree ≤ 2 := by
    apply (totalDegree_sub_C_le _ _).trans
    apply (totalDegree_sub _ _).trans
    simp [totalDegree_X, totalDegree_X_pow]
  refine ⟨∏ b ∈ B, Q b, ?_, ?_, ?_⟩
  · apply Finset.prod_ne_zero_iff.mpr
    intro b _ hb
    -- The factor takes value one at the point `(0, b 1 + 1)`.
    have he : eval (![0, b 1 + 1] : Fin 2 → ZMod p) (Q b) = 1 := by
      simp [Q, map_sub, map_pow]
    rw [hb, map_zero] at he
    exact zero_ne_one he
  · calc
      _ ≤ ∑ b ∈ B, (Q b).totalDegree := totalDegree_finsetProd _ _
      _ ≤ ∑ _b ∈ B, 2 := Finset.sum_le_sum (fun b _ => hQ b)
      _ = 2 * B.card := by simp [Nat.mul_comm]
      _ ≤ 2 * k := Nat.mul_le_mul_left 2 hB
  · apply (numOffCurve_eq_zero_iff _ _).2
    intro a ha
    let b : Fin 2 → ZMod p := ![a 0 + (-a 0), a 1 + 2 * (-a 0) * a 0 + (-a 0) ^ 2]
    have hb : b ∈ B := Finset.mem_filter.mpr ⟨hshear a ha (-a 0), by simp [b]⟩
    have hb1 : b 1 = a 1 - a 0 ^ 2 := by
      change a 1 + 2 * (-a 0) * a 0 + (-a 0) ^ 2 = a 1 - a 0 ^ 2
      ring
    rw [eval_prod]
    exact Finset.prod_eq_zero hb (by simp [Q, map_sub, map_pow, hb1])

/-- The open case supplies the prime threshold; the exact cover needs none.
The larger of the two degree bounds works in both cases. -/
theorem main : H1 → H2 → type_of% @Green68.green_68.variants.bounded_intersection := by
  intro h₁ h₂ k
  obtain ⟨d₂, hd₂⟩ := h₂ k
  refine ⟨max (2 * k) d₂, ?_⟩
  intro ε hε
  obtain ⟨p₀, hp₀⟩ := hd₂ ε hε
  refine ⟨p₀, ?_⟩
  intro p hp hp_le A hA
  by_cases h : ∀ a ∈ A, ∀ t : ZMod p, ![a 0 + t, a 1 + 2 * t * a 0 + t ^ 2] ∈ A
  · obtain ⟨F, hF, hdeg, hzero⟩ := h₁ k p A hA h
    refine ⟨F, hF, hdeg.trans (le_max_left _ _), ?_⟩
    rw [hzero, Nat.cast_zero]
    exact mul_nonneg hε.le (Nat.cast_nonneg p)
  · obtain ⟨F, hF, hdeg, hoff⟩ := hp₀ p hp_le A hA h
    exact ⟨F, hF, hdeg.trans (le_max_right _ _), hoff⟩

end OMA.R_Green68_green_68_variants_bounded_intersection_R2
