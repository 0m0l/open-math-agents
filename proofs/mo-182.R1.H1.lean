import OMAReductions.R_mo_182_R1

-- Credit: @bigdegenenergy

open scoped BigOperators

private theorem rank_le_four_of_product_span {B : Type} [Ring B] [Algebra ℂ B]
    (U V : Submodule ℂ B) (E : B) (hU : Module.rank ℂ U = 2)
    (hV : V ≤ Submodule.span ℂ {z | ∃ x y : U, z = (x : B) * E * (y : B)}) :
    Module.rank ℂ V ≤ 4 := by
  classical
  have : Module.Finite ℂ U := Module.rank_lt_aleph0_iff.mp (by rw [hU]; norm_num)
  let b : Module.Basis (Fin 2) ℂ U :=
    Module.finBasisOfFinrankEq ℂ U (Module.finrank_eq_of_rank_eq (n := 2) hU)
  let g : Fin 2 × Fin 2 → B := fun ij => (b ij.1 : B) * E * (b ij.2 : B)
  let s : Finset B := Finset.univ.image g
  have hg (i j : Fin 2) : g (i, j) ∈ Submodule.span ℂ (s : Set B) :=
    Submodule.subset_span (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)
  have hexpand (x : U) : (∑ i, b.repr x i • (b i : B)) = (x : B) := by
    simpa only [map_sum, map_smul, Submodule.subtype_apply] using
      congrArg (fun z : U => U.subtype z) (b.sum_repr x)
  have hspan : Submodule.span ℂ {z | ∃ x y : U, z = (x : B) * E * (y : B)} ≤
      Submodule.span ℂ (s : Set B) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, y, rfl⟩
    have heq : (x : B) * E * (y : B) = ∑ i, ∑ j, b.repr x i • (b.repr y j • g (i, j)) := by
      conv_lhs => rw [← hexpand x, ← hexpand y]
      simp only [Finset.sum_mul]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm]
    rw [heq]
    exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (hg i j))
  have hcard : s.card ≤ 4 := by
    simpa [s, Fintype.card_prod] using
      (Finset.card_image_le (s := (Finset.univ : Finset (Fin 2 × Fin 2))) (f := g))
  exact (Submodule.rank_mono (hV.trans hspan)).trans
    ((rank_span_finset_le s).trans (by exact_mod_cast hcard))

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_mo_182_R1.H1 := by
  unfold OMA.R_mo_182_R1.H1
  intro H _ _ _ M e hr hs
  let U := (OMA.S_mo_182.relativeCommutant (M 0) (M 2)).toSubalgebra.toSubmodule
  let V := (OMA.S_mo_182.relativeCommutant (M 0) (M 3)).toSubalgebra.toSubmodule
  change Module.rank ℂ U = 2 at hr
  change V ≤ Submodule.span ℂ {z | ∃ x y : U, z = (x : H →L[ℂ] H) * e 1 * (y : H →L[ℂ] H)} at hs
  change Module.rank ℂ V ≤ 4
  exact rank_le_four_of_product_span U V (e 1) hr hs
