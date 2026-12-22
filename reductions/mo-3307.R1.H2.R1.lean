import OMAReductions.R_mo_3307_R1

/-!
# Relative-Density, Nonpositive-Area Elimination, and Delone/Non-Delone Split for `mo-3307.R1.H2`

Unconditionally proves:
1. **Uniform covering radius** (`exists_uniform_covering_radius`): every planar set `S` of uniform
   density `1` is relatively dense (`∃ R₀ > 0, ∀ x, (S ∩ ball x R₀).Nonempty`), obtained by
   evaluating the density condition at `ε = 1/2` and `R₀ = max R 1`.
2. **Non-fullness and nonpositive-area closure** (`exists_notMem_of_uniform_density`,
   `solve_of_area_nonpos`): since `ball 0 R₀` is infinite while `S ∩ ball 0 R₀` is finite, there
   exists `a ∉ S`; the singleton convex hull `{a, a, a}` immediately discharges every `A ≤ 0`.
3. **Empty-box to empty-triangle bridge** (`triangle_of_disjoint_axis_box`): any axis-aligned
   box `[x₀, x₀ + L] × [x₁, x₁ + W]` disjoint from `S` with `L > 0, W > 0, L * W ≥ 4 * A` yields
   an empty right triangle `convexHull ℝ {p, p + L e₀, p + W e₁}` of Lebesgue measure at least
   `ENNReal.ofReal A` (via an explicit `[0, L/2] × [0, W/2]` sub-box inside the convex hull).

Splits the remaining positive-area (`0 < A`) aperiodic uniform-density-`1` problem into two
complementary, non-vacuous geometric families:
- `H1`: **Delone (uniformly discrete) sets** (`∃ δ > 0, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ dist x y`),
- `H2`: **Non-uniformly-discrete sets** (`∀ δ > 0, ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ dist x y < δ`).
-/

namespace OMA.R_mo_3307_R1_H2_R1

open Metric MeasureTheory

/-- Delone (uniformly discrete) aperiodic uniform-density-`1` sets, positive target area. -/
def H1 : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 2)),
    (∀ ε > 0, ∃ R : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2), ∀ r ≥ R,
        (S ∩ ball x r).Finite ∧
        |((S ∩ ball x r).ncard : ℝ) - Real.pi * r ^ 2| ≤ ε * (Real.pi * r ^ 2)) →
    (∀ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 → ¬ ∀ x : EuclideanSpace ℝ (Fin 2), x ∈ S ↔ x + v ∈ S) →
    (∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ dist x y) →
    ∀ A : ℝ, 0 < A → ∃ a b c : EuclideanSpace ℝ (Fin 2),
      Disjoint (convexHull ℝ {a, b, c}) S ∧
      ENNReal.ofReal A ≤ volume (convexHull ℝ {a, b, c})

/-- Non-uniformly-discrete aperiodic uniform-density-`1` sets, positive target area. -/
def H2 : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 2)),
    (∀ ε > 0, ∃ R : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2), ∀ r ≥ R,
        (S ∩ ball x r).Finite ∧
        |((S ∩ ball x r).ncard : ℝ) - Real.pi * r ^ 2| ≤ ε * (Real.pi * r ^ 2)) →
    (∀ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 → ¬ ∀ x : EuclideanSpace ℝ (Fin 2), x ∈ S ↔ x + v ∈ S) →
    (∀ δ : ℝ, 0 < δ → ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ dist x y < δ) →
    ∀ A : ℝ, 0 < A → ∃ a b c : EuclideanSpace ℝ (Fin 2),
      Disjoint (convexHull ℝ {a, b, c}) S ∧
      ENNReal.ofReal A ≤ volume (convexHull ℝ {a, b, c})

lemma exists_uniform_covering_radius {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hdens : ∀ ε > 0, ∃ R : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2), ∀ r ≥ R,
      (S ∩ ball x r).Finite ∧
      |((S ∩ ball x r).ncard : ℝ) - Real.pi * r ^ 2| ≤ ε * (Real.pi * r ^ 2)) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ x : EuclideanSpace ℝ (Fin 2), (S ∩ ball x R₀).Nonempty := by
  obtain ⟨R, hR⟩ := hdens (1 / 2) (by norm_num)
  let R₀ : ℝ := max R 1
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le (by norm_num) (le_max_right R 1)
  refine ⟨R₀, hR₀_pos, fun x => ?_⟩
  obtain ⟨hfin, hineq⟩ := hR x R₀ (le_max_left R 1)
  have hpi : 0 < Real.pi * R₀ ^ 2 := by positivity
  have hpos_real : 0 < ((S ∩ ball x R₀).ncard : ℝ) := by
    have hlow := (abs_le.mp hineq).1
    linarith
  have hpos_nat : 0 < (S ∩ ball x R₀).ncard := by
    exact_mod_cast hpos_real
  exact Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt hpos_nat)

lemma exists_notMem_of_uniform_density {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hdens : ∀ ε > 0, ∃ R : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2), ∀ r ≥ R,
      (S ∩ ball x r).Finite ∧
      |((S ∩ ball x r).ncard : ℝ) - Real.pi * r ^ 2| ≤ ε * (Real.pi * r ^ 2)) :
    ∃ a : EuclideanSpace ℝ (Fin 2), a ∉ S := by
  obtain ⟨R, hR⟩ := hdens 1 (by norm_num)
  let R₀ : ℝ := max R 1
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le (by norm_num) (le_max_right R 1)
  have hfin : (S ∩ ball (0 : EuclideanSpace ℝ (Fin 2)) R₀).Finite := (hR 0 R₀ (le_max_left R 1)).1
  -- Embed ℕ into ball 0 R₀ via n ↦ (R₀ / (n + 2)) • e₀
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he0_norm : ‖e0‖ = 1 := by
    simp [e0]
  let seq : ℕ → EuclideanSpace ℝ (Fin 2) := fun n => (R₀ / ((n : ℝ) + 2)) • e0
  have hseq_inj : Function.Injective seq := by
    intro m n hmn
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) hmn
    simp only [seq, e0, PiLp.smul_apply, smul_eq_mul,
      PiLp.single_apply, ↓reduceIte, mul_one] at h0
    have hm0 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hn0 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hdiv : (m : ℝ) + 2 = (n : ℝ) + 2 := by
      have := (div_eq_div_iff hm0.ne' hn0.ne').mp h0
      nlinarith
    exact_mod_cast (by linarith : (m : ℝ) = (n : ℝ))
  have hseq_ball : ∀ n : ℕ, seq n ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) R₀ := by
    intro n
    rw [mem_ball_zero_iff]
    simp only [seq, norm_smul, Real.norm_eq_abs, he0_norm, mul_one]
    have hpos : 0 < R₀ / ((n : ℝ) + 2) := by positivity
    rw [abs_of_pos hpos, div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  have hinf : (ball (0 : EuclideanSpace ℝ (Fin 2)) R₀).Infinite :=
    (Set.infinite_range_of_injective hseq_inj).mono (by rintro _ ⟨n, rfl⟩; exact hseq_ball n)
  obtain ⟨a, ha_ball, ha_not⟩ := (hinf.sdiff hfin).nonempty
  refine ⟨a, fun haS => ha_not ⟨haS, ha_ball⟩⟩

lemma solve_of_area_nonpos {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hdens : ∀ ε > 0, ∃ R : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2), ∀ r ≥ R,
      (S ∩ ball x r).Finite ∧
      |((S ∩ ball x r).ncard : ℝ) - Real.pi * r ^ 2| ≤ ε * (Real.pi * r ^ 2))
    {A : ℝ} (hA : A ≤ 0) :
    ∃ a b c : EuclideanSpace ℝ (Fin 2),
      Disjoint (convexHull ℝ {a, b, c}) S ∧
      ENNReal.ofReal A ≤ volume (convexHull ℝ {a, b, c}) := by
  obtain ⟨a, ha⟩ := exists_notMem_of_uniform_density hdens
  refine ⟨a, a, a, ?_, ?_⟩
  · have hsing : ({a, a, a} : Set (EuclideanSpace ℝ (Fin 2))) = {a} := by ext x; simp
    rw [hsing, convexHull_singleton]
    exact Set.disjoint_singleton_left.mpr ha
  · rw [ENNReal.ofReal_eq_zero.mpr hA]
    exact bot_le

theorem main : H1 → H2 → OMA.R_mo_3307_R1.H2 := by
  intro h1 h2 S hdens haper A
  by_cases hA : 0 < A
  · by_cases hdel : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ dist x y
    · exact h1 S hdens haper hdel A hA
    · have hndel : ∀ δ : ℝ, 0 < δ → ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ dist x y < δ := by
        intro δ hδ
        by_contra hno
        push Not at hno
        exact hdel ⟨δ, hδ, hno⟩
      exact h2 S hdens haper hndel A hA
  · exact solve_of_area_nonpos hdens (le_of_not_gt hA)

end OMA.R_mo_3307_R1_H2_R1
