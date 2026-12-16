import OMAReductions.R_wp_hadwiger_conjecture_R1_H2_R1_H2_R1

-- Sub-reduction wp-hadwiger-conjecture.R1.H2.R1.H2.R1.H2.R1 of step
-- wp-hadwiger-conjecture.R1.H2.R1.H2.R1.H2 (remaining centrally asymmetric convex bodies in ℝ³).
--
-- Proved here, in every dimension:
--   * vertex criterion: if `K = conv P` for a finite set `P`, and `m` strict homothets
--     `s_i K + v_i` (`0 < s_i < 1`) cover the finite set `P` alone, then `m` strict homothets
--     cover all of `K`. Each point `x ∈ K` is `x = (1 - c) y + c a` with `y ∈ K`, `a ∈ P`,
--     `c = 1 / (|P| + 1)`. If `a = s_i y' + v_i`, then `x` lies in the homothet of ratio
--     `1 - c (1 - s_i) < 1` and translation `c v_i`.
--   * consequently every polytope with at most `m ≥ 1` vertices is covered by `m` strict
--     homothets; in particular every convex polytope in ℝ³ with at most 7 vertices satisfies
--     the strict Hadwiger bound `CoveredBy K 7`.
-- Remaining hypotheses:
--   * H1: a polytope that is not the hull of any 7 points: cover only its finite generating set
--     by 7 strict homothets of the body (a finite covering problem);
--   * H2: non-polytopal asymmetric bodies.

namespace OMA.R_wp_hadwiger_conjecture_R1_H2_R1_H2_R1_H2_R1

open OMA.S_wp_hadwiger_conjecture

theorem peel_vertex {n : ℕ} (P : Finset (Fin n → ℝ)) {x : Fin n → ℝ}
    (hx : x ∈ convexHull ℝ (P : Set (Fin n → ℝ))) :
    ∃ a ∈ P, ∃ y ∈ convexHull ℝ (P : Set (Fin n → ℝ)),
      x = (1 - 1 / ((P.card : ℝ) + 1)) • y + (1 / ((P.card : ℝ) + 1)) • a := by
  classical
  set c : ℝ := 1 / ((P.card : ℝ) + 1) with hc_def
  have hne : P.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp at hx
  have hcard : (0 : ℝ) < P.card := by exact_mod_cast hne.card_pos
  have hc0 : 0 < c := by positivity
  have hc1 : c < 1 := by
    rw [hc_def, div_lt_one (by positivity)]
    linarith
  have hcc : (P.card : ℝ) * c ≤ 1 := by
    rw [hc_def, mul_one_div, div_le_one (by positivity)]
    linarith
  rw [Finset.convexHull_eq] at hx
  obtain ⟨w, hw0, hw1, hwx⟩ := hx
  have hxsum : ∑ z ∈ P, w z • z = x := by
    rw [← hwx, Finset.centerMass, hw1, inv_one, one_smul]
    rfl
  obtain ⟨a, ha, hca⟩ : ∃ a ∈ P, c ≤ w a := by
    apply Finset.exists_le_of_sum_le hne
    rw [Finset.sum_const, nsmul_eq_mul, hw1]
    exact hcc
  have hr : 0 < 1 - c := by linarith
  let u : (Fin n → ℝ) → ℝ := fun z => (w z - if z = a then c else 0) / (1 - c)
  have hu0 : ∀ z ∈ P, 0 ≤ u z := by
    intro z hz
    apply div_nonneg _ hr.le
    by_cases hza : z = a
    · subst hza
      simp only [if_true]
      linarith
    · simp only [hza, if_false, sub_zero]
      exact hw0 z hz
  have hu1 : ∑ z ∈ P, u z = 1 := by
    simp only [u]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, hw1, Finset.sum_ite_eq' P a, if_pos ha]
    exact div_self hr.ne'
  refine ⟨a, ha, ∑ z ∈ P, u z • z, ?_, ?_⟩
  · exact (convex_convexHull ℝ (P : Set (Fin n → ℝ))).sum_mem hu0 hu1
      (fun z hz => subset_convexHull ℝ _ (Finset.mem_coe.2 hz))
  · have key : ∀ z, (1 - c) • (u z • z) = w z • z - (if z = a then c • a else 0) := by
      intro z
      rw [smul_smul]
      have h1 : (1 - c) * u z = w z - if z = a then c else 0 := by
        simp only [u]
        field_simp
      rw [h1, sub_smul]
      by_cases hza : z = a
      · subst hza
        simp
      · simp [hza]
    rw [Finset.smul_sum, Finset.sum_congr rfl (fun z _ => key z), Finset.sum_sub_distrib,
      Finset.sum_ite_eq' P a, if_pos ha, hxsum]
    abel

theorem cover_of_vertices {n m : ℕ} (P : Finset (Fin n → ℝ)) (s : Fin m → ℝ)
    (v : Fin m → Fin n → ℝ) (hs : ∀ i, 0 < s i ∧ s i < 1)
    (hcov : (P : Set (Fin n → ℝ)) ⊆
      ⋃ i, (fun x => s i • x + v i) '' convexHull ℝ (P : Set (Fin n → ℝ))) :
    CoveredBy (convexHull ℝ (P : Set (Fin n → ℝ))) m := by
  rcases P.eq_empty_or_nonempty with rfl | hne
  · refine ⟨fun _ => 1 / 2, fun _ => 0, fun _ => by norm_num, ?_⟩
    simp
  set c : ℝ := 1 / ((P.card : ℝ) + 1) with hc_def
  have hc0 : 0 < c := by positivity
  have hc1 : c < 1 := by
    rw [hc_def, div_lt_one (by positivity)]
    have : (0 : ℝ) < P.card := by exact_mod_cast hne.card_pos
    linarith
  refine ⟨fun i => (1 - c) + c * s i, fun i => c • v i, fun i => ?_, ?_⟩
  · obtain ⟨h0, h1⟩ := hs i
    constructor
    · nlinarith
    · nlinarith
  · intro x hx
    obtain ⟨a, ha, y, hy, hxy⟩ := peel_vertex P hx
    obtain ⟨i, y', hy', hay⟩ := Set.mem_iUnion.1 (hcov (Finset.mem_coe.2 ha))
    simp only at hay
    obtain ⟨h0, _⟩ := hs i
    have ht : 0 < (1 - c) + c * s i := by nlinarith
    let z : Fin n → ℝ :=
      ((1 - c) / ((1 - c) + c * s i)) • y + (c * s i / ((1 - c) + c * s i)) • y'
    have hz : z ∈ convexHull ℝ (P : Set (Fin n → ℝ)) := by
      apply convex_convexHull ℝ (P : Set (Fin n → ℝ)) hy hy'
      · exact div_nonneg (by linarith) ht.le
      · exact div_nonneg (by positivity) ht.le
      · rw [← add_div]
        exact div_self ht.ne'
    refine Set.mem_iUnion.2 ⟨i, z, hz, ?_⟩
    simp only
    rw [hxy, ← hay]
    ext k
    simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← hc_def]
    field_simp
    ring

theorem vertices_small {n m : ℕ} (P : Finset (Fin n → ℝ)) (hm : P.card ≤ m) :
    ∃ (s : Fin m → ℝ) (v : Fin m → Fin n → ℝ), (∀ i, 0 < s i ∧ s i < 1) ∧
      (P : Set (Fin n → ℝ)) ⊆
        ⋃ i, (fun x => s i • x + v i) '' convexHull ℝ (P : Set (Fin n → ℝ)) := by
  classical
  refine ⟨fun _ => 1 / 2, fun i => if h : i.val < P.card then
      (1 / 2 : ℝ) • (P.equivFin.symm ⟨i.val, h⟩).val else 0,
    fun _ => by norm_num, ?_⟩
  intro a ha
  have ha' : a ∈ P := Finset.mem_coe.1 ha
  let j : Fin P.card := P.equivFin ⟨a, ha'⟩
  refine Set.mem_iUnion.2 ⟨⟨j.val, lt_of_lt_of_le j.isLt hm⟩, a,
    subset_convexHull ℝ _ ha, ?_⟩
  have hj : (P.equivFin.symm ⟨j.val, j.isLt⟩).val = a := by
    simp [j]
  simp only [dif_pos j.isLt, hj]
  ext k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem hull_small {n m : ℕ} (P : Finset (Fin n → ℝ)) (hm : P.card ≤ m) :
    CoveredBy (convexHull ℝ (P : Set (Fin n → ℝ))) m := by
  obtain ⟨s, v, hs, hcov⟩ := vertices_small P hm
  exact cover_of_vertices P s v hs hcov

def H1 : Prop :=
  ∀ P : Finset (Fin 3 → ℝ), 8 ≤ P.card →
    (interior (convexHull ℝ (P : Set (Fin 3 → ℝ)))).Nonempty →
    (¬ ∃ c : Fin 3 → ℝ, ∀ x, c + x ∈ convexHull ℝ (P : Set (Fin 3 → ℝ)) ↔
      c - x ∈ convexHull ℝ (P : Set (Fin 3 → ℝ))) →
    ¬ ((∃ p : Fin 4 → (Fin 3 → ℝ),
          convexHull ℝ (P : Set (Fin 3 → ℝ)) = convexHull ℝ (Set.range p)) ∨
      (∃ f : (Fin 3 → ℝ) ≃ᵃ[ℝ] (Fin 3 → ℝ),
        convexHull ℝ (P : Set (Fin 3 → ℝ)) = f '' {x : Fin 3 → ℝ | 0 ≤ x 2 ∧ x 2 ≤ 1 ∧
          0 ≤ x 0 ∧ x 0 ≤ 1 - x 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 - x 2}) ∨
      (∃ f : (Fin 3 → ℝ) ≃ᵃ[ℝ] (Fin 3 → ℝ),
        convexHull ℝ (P : Set (Fin 3 → ℝ)) = f '' {x : Fin 3 → ℝ |
          0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1})) →
    (∀ Q : Finset (Fin 3 → ℝ), Q.card ≤ 7 →
      convexHull ℝ (P : Set (Fin 3 → ℝ)) ≠ convexHull ℝ (Q : Set (Fin 3 → ℝ))) →
    ∃ (s : Fin 7 → ℝ) (v : Fin 7 → Fin 3 → ℝ), (∀ i, 0 < s i ∧ s i < 1) ∧
      (P : Set (Fin 3 → ℝ)) ⊆
        ⋃ i, (fun x => s i • x + v i) '' convexHull ℝ (P : Set (Fin 3 → ℝ))

def H2 : Prop :=
  ∀ K : Set (Fin 3 → ℝ), IsCompact K → Convex ℝ K → (interior K).Nonempty →
    (¬ ∃ c : Fin 3 → ℝ, ∀ x, c + x ∈ K ↔ c - x ∈ K) →
    ¬ ((∃ p : Fin 4 → (Fin 3 → ℝ), K = convexHull ℝ (Set.range p)) ∨
      (∃ f : (Fin 3 → ℝ) ≃ᵃ[ℝ] (Fin 3 → ℝ),
        K = f '' {x : Fin 3 → ℝ | 0 ≤ x 2 ∧ x 2 ≤ 1 ∧
          0 ≤ x 0 ∧ x 0 ≤ 1 - x 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 - x 2}) ∨
      (∃ f : (Fin 3 → ℝ) ≃ᵃ[ℝ] (Fin 3 → ℝ),
        K = f '' {x : Fin 3 → ℝ |
          0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1})) →
    (∀ P : Finset (Fin 3 → ℝ), K ≠ convexHull ℝ (P : Set (Fin 3 → ℝ))) →
    CoveredBy K 7

theorem main : H1 → H2 → OMA.R_wp_hadwiger_conjecture_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 K hc hv hi hasym hfam
  by_cases hpoly : ∃ P : Finset (Fin 3 → ℝ), K = convexHull ℝ (P : Set (Fin 3 → ℝ))
  · obtain ⟨P, rfl⟩ := hpoly
    by_cases hsmall : ∃ Q : Finset (Fin 3 → ℝ), Q.card ≤ 7 ∧
        convexHull ℝ (P : Set (Fin 3 → ℝ)) = convexHull ℝ (Q : Set (Fin 3 → ℝ))
    · obtain ⟨Q, hQ, hPQ⟩ := hsmall
      rw [hPQ]
      exact hull_small Q hQ
    · push Not at hsmall
      have h8 : 8 ≤ P.card := by
        by_contra h
        exact hsmall P (by omega) rfl
      obtain ⟨s, v, hs, hcov⟩ := h1 P h8 hi hasym hfam hsmall
      exact cover_of_vertices P s v hs hcov
  · push Not at hpoly
    exact h2 K hc hv hi hasym hfam hpoly

end OMA.R_wp_hadwiger_conjecture_R1_H2_R1_H2_R1_H2_R1
