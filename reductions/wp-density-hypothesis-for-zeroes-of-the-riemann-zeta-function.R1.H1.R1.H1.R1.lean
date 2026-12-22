import OMAReductions.R_wp_density_hypothesis_for_zeroes_of_the_riemann_zeta_function_R1_H1_R1

/-!
# Passing from spaced ordinates to a count with multiplicities

Greedily retain a point and discard its open unit neighbourhood in height.
Every discarded cluster costs at most the local mass bound, including all
multiplicities on a single ordinate. Only the retained points enter the
global estimate, which counts each of them once.
-/

namespace OMA.R_wp_density_hypothesis_for_zeroes_of_the_riemann_zeta_function_R1_H1_R1_H1_R1

/-- Local mass in a window of radius one, uniformly in its centre. -/
def H1 : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ T : ℝ, 2 ≤ T → ∀ (t : ℝ) (S : Finset ℂ),
    (∀ z ∈ S, 1 / 2 ≤ z.re ∧ z.re ≤ 1 ∧ 0 < z.im ∧
      z.im ≤ T ∧ |z.im - t| < 1) →
    (∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ)) ≤ A * Real.log T

/-- Packing bound for zeros with mutually separated imaginary parts. -/
def H2 : Prop :=
  ∀ q δ : ℚ, (1 / 2 : ℚ) < q → q ≤ 3 / 4 → 0 < δ → δ ≤ 2 * q - 1 →
    ∃ B : ℝ, 0 < B ∧ ∀ T : ℝ, 2 ≤ T → ∀ P : Finset ℂ,
      (∀ z ∈ P, (q : ℝ) ≤ z.re ∧ z.re ≤ 1 ∧ 0 < z.im ∧
        z.im ≤ T ∧ riemannZeta z = 0) →
      (∀ x ∈ P, ∀ y ∈ P, x ≠ y → 1 ≤ |x.im - y.im|) →
      (P.card : ℝ) ≤ B * T ^ (2 * (1 - (q : ℝ)) + (δ : ℝ))

private lemma extract_spaced (w : ℂ → ℝ) (L : ℝ) (S : Finset ℂ)
    (hL : ∀ t : ℝ, ∀ U ⊆ S, (∀ z ∈ U, |z.im - t| < 1) → ∑ z ∈ U, w z ≤ L) :
    ∃ P ⊆ S, (∀ x ∈ P, ∀ y ∈ P, x ≠ y → 1 ≤ |x.im - y.im|) ∧
      ∑ z ∈ S, w z ≤ P.card * L := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨∅, by simp⟩
    let far (z : ℂ) := 1 ≤ |z.im - x.im|
    let T := S.filter far
    have hT : T ⊆ S := Finset.filter_subset _ _
    have hxT : x ∉ T := by simp [T, far]
    have hlt : T ⊂ S := (Finset.ssubset_iff_of_subset hT).2 ⟨x, hx, hxT⟩
    obtain ⟨P, hP, hsep, hsum⟩ := ih T hlt fun t U hu => hL t U (hu.trans hT)
    have hfar (z : ℂ) (hz : z ∈ P) : 1 ≤ |z.im - x.im| :=
      (Finset.mem_filter.mp (hP hz)).2
    refine ⟨insert x P, Finset.insert_subset hx (hP.trans hT), ?_, ?_⟩
    · intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with rfl | hpa <;>
        rcases Finset.mem_insert.mp hb with rfl | hb
      · exact (hab rfl).elim
      · rw [abs_sub_comm]
        exact hfar b hb
      · exact hfar a hpa
      · exact hsep a hpa b hb hab
    · have hnear := hL x.im (S.filter fun z => ¬ far z) (Finset.filter_subset _ _)
        fun z hz => lt_of_not_ge (Finset.mem_filter.mp hz).2
      rw [← Finset.sum_filter_add_sum_filter_not S far w,
        Finset.card_insert_of_notMem (fun h => hxT (hP h)), Nat.cast_add, Nat.cast_one,
        add_mul, one_mul]
      exact add_le_add hsum hnear

theorem main : H1 → H2 →
    OMA.R_wp_density_hypothesis_for_zeroes_of_the_riemann_zeta_function_R1_H1_R1.H1 := by
  classical
  rintro ⟨A, hA, ha⟩ hpack q δ hq hq' hδ hδ'
  have hσ : 1 / 2 < (q : ℝ) := by
    have h : ((1 / 2 : ℚ) : ℝ) < (q : ℝ) := Rat.cast_lt.mpr hq
    push_cast at h
    exact h
  have he : 0 < (δ : ℝ) / 2 := half_pos (by exact_mod_cast hδ)
  obtain ⟨B, hB, hb⟩ := hpack q (δ / 2) hq hq' (half_pos hδ) (by linarith)
  refine ⟨B * A / ((δ : ℝ) / 2), div_pos (mul_pos hB hA) he, fun T hT => ?_⟩
  have ht : 0 < T := by linarith
  let D := {z : ℂ | (q : ℝ) ≤ z.re ∧ z.re ≤ 1 ∧ 0 < z.im ∧ z.im ≤ T}
  have hfin : (D ∩ Function.support (analyticOrderNatAt riemannZeta)).Finite :=
    OMA.R_wp_density_hypothesis_for_zeroes_of_the_riemann_zeta_function_R1.dh_finite_zero_support
      (σ := (q : ℝ)) (T := T) Set.Subset.rfl
  let S := hfin.toFinset
  have hmem (z : ℂ) (hz : z ∈ S) : z ∈ D ∧ riemannZeta z = 0 := by
    have hm := hfin.mem_toFinset.mp hz
    refine ⟨hm.1, ?_⟩
    by_contra hn
    exact hm.2 (by simp [analyticOrderNatAt, analyticOrderAt_eq_zero.mpr (.inr hn)])
  let L := A * Real.log T
  have hL : ∀ t : ℝ, ∀ U ⊆ S, (∀ z ∈ U, |z.im - t| < 1) →
      (∑ z ∈ U, (analyticOrderNatAt riemannZeta z : ℝ)) ≤ L := by
    intro t U hu hnear
    apply ha T hT t U
    intro z hz
    obtain ⟨hz₁, hz₂, hz₃, hz₄⟩ := (hmem z (hu hz)).1
    exact ⟨hσ.le.trans hz₁, hz₂, hz₃, hz₄, hnear z hz⟩
  obtain ⟨P, hp, hsep, hsum⟩ :=
    extract_spaced (fun z => analyticOrderNatAt riemannZeta z) L S hL
  have hcard := hb T hT P (fun z hz => by
    obtain ⟨⟨h₁, h₂, h₃, h₄⟩, he⟩ := hmem z (hp hz)
    exact ⟨h₁, h₂, h₃, h₄, he⟩) hsep
  rw [finsum_mem_eq_sum _ hfin, Nat.cast_sum]
  push_cast at hcard
  have hlog : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  refine hsum.trans ((mul_le_mul_of_nonneg_right hcard (mul_nonneg hA.le hlog)).trans ?_)
  calc
    _ ≤ B * T ^ (2 * (1 - (q : ℝ)) + (δ : ℝ) / 2) *
        (A * (T ^ ((δ : ℝ) / 2) / ((δ : ℝ) / 2))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.log_le_rpow_div ht.le he) hA.le) (by positivity)
    _ = B * A / ((δ : ℝ) / 2) *
        (T ^ (2 * (1 - (q : ℝ)) + (δ : ℝ) / 2) * T ^ ((δ : ℝ) / 2)) := by ring
    _ = _ := by
      rw [← Real.rpow_add ht, show 2 * (1 - (q : ℝ)) + (δ : ℝ) / 2 + (δ : ℝ) / 2 =
        2 * (1 - (q : ℝ)) + (δ : ℝ) by ring]

end OMA.R_wp_density_hypothesis_for_zeroes_of_the_riemann_zeta_function_R1_H1_R1_H1_R1
