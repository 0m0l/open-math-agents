import OMAStatements.S_mo_477283
import Mathlib

namespace OMA.MO477283

private noncomputable def e3 (a b c : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![a, b, c]

private noncomputable def v : Fin 3 → EuclideanSpace ℝ (Fin 3)
  | 0 => e3 (3 / 5) 0 (4 / 5)
  | 1 => e3 (-3 / 5) 0 (4 / 5)
  | 2 => e3 0 (3 / 5) (4 / 5)

private lemma inner_e3 (x y : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  ring

private lemma v_norm (i : Fin 3) : ‖v i‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  fin_cases i <;> simp [v, e3, Fin.sum_univ_three] <;> norm_num

private lemma v_affineIndependent : AffineIndependent ℝ v := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw hsum
  rw [Finset.univ.weightedVSub_eq_linear_combination hw] at hsum
  have h k := congrArg (· k) hsum
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp [v, e3, Fin.sum_univ_three] at h0 h1 h2
  intro i
  fin_cases i <;> dsimp <;> linarith

private lemma mem_affineSpan_v_coord2 {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ affineSpan ℝ (Set.range v)) : x 2 = 4 / 5 := by
  let H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)) :=
    { carrier := {y | y 2 = 4 / 5}
      smul_vsub_vadd_mem' := fun c p₁ p₂ p₃ hp₁ hp₂ hp₃ => by simp_all }
  refine (affineSpan_le.2 ?_ : _ ≤ H) hx
  rintro _ ⟨i, rfl⟩
  change v i 2 = 4 / 5
  fin_cases i <;> simp [v, e3]

-- Same counterexample as the merged proof by @Andyi955. A vertex of s off the facets carrying
-- H0, T 0 and T 1 lies on all three; H0 ∩ T 0 ∩ T 1 is empty.
private lemma main_disproof : ¬ (type_of% @OMA.S_mo_477283.main) := by
  intro hmain
  obtain ⟨s, hs⟩ := hmain 3 (by omega) v v_norm v_affineIndependent
  have mem : ∀ x ∈ insert (affineSpan ℝ (Set.range v) : Set (EuclideanSpace ℝ (Fin 3)))
      (Set.range fun i => OMA.S_mo_477283.tangentHyperplane (v i)),
      ∃ j, OMA.S_mo_477283.facetHyperplane s j = x := fun x hx => by rwa [← hs] at hx
  obtain ⟨j0, hj0⟩ := mem _ (Set.mem_insert _ _)
  obtain ⟨j1, hj1⟩ := mem (OMA.S_mo_477283.tangentHyperplane (v 0)) (Set.mem_insert_of_mem _ ⟨0, rfl⟩)
  obtain ⟨j2, hj2⟩ := mem (OMA.S_mo_477283.tangentHyperplane (v 1)) (Set.mem_insert_of_mem _ ⟨1, rfl⟩)
  obtain ⟨j, h0, h1, h2⟩ :=
    (by decide : ∀ a b c : Fin 4, ∃ j, j ≠ a ∧ j ≠ b ∧ j ≠ c) j0 j1 j2
  have f k (hk : j ≠ k) : s.points j ∈ OMA.S_mo_477283.facetHyperplane s k :=
    subset_affineSpan ℝ _ ⟨j, hk, rfl⟩
  have hp := mem_affineSpan_v_coord2 (hj0 ▸ f j0 h0)
  have e1 : inner ℝ (s.points j - v 0) (v 0) = 0 := (hj1 ▸ f j1 h1 :)
  have e2 : inner ℝ (s.points j - v 1) (v 1) = 0 := (hj2 ▸ f j2 h2 :)
  rw [inner_e3] at e1 e2
  simp [v, e3] at e1 e2
  linarith

end OMA.MO477283

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_477283.main) :=
  OMA.MO477283.main_disproof
