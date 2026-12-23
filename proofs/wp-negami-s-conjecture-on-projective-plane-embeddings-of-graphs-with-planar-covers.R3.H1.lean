import OMAReductions.R_wp_negami_s_conjecture_on_projective_plane_embeddings_of_graphs_with_planar_covers_R3

/-!
A planar drawing lies in the standard affine chart of the projective plane.
No finiteness is needed for the transfer of drawings along a continuous injection.
-/

open OMA.S_wp_negami_s_conjecture_on_projective_plane_embeddings_of_graphs_with_planar_covers
open Set

namespace AffineDrawing

theorem transfer {V X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {G : SimpleGraph V} (g : X → Y) (cg : Continuous g) (ig : Function.Injective g)
    (h : Embeds (X := X) G) : Embeds (X := Y) G := by
  obtain ⟨p, a, ha, cross⟩ := h
  refine ⟨⟨g ∘ p, ig.comp p.injective⟩, fun e => g ∘ a e, ?_, ?_⟩
  · intro e
    obtain ⟨hc, hi, he, hv⟩ := ha e
    refine ⟨cg.comp hc, ig.comp hi, ?_, ?_⟩
    · simpa only [image_pair, image_image, Function.comp_apply, Function.comp_def,
        Function.Embedding.coeFn_mk] using congrArg (Set.image g) he
    · change range (g ∘ a e) ∩ range (g ∘ p) ⊆ (g ∘ p) '' _
      rw [range_comp, range_comp, ← image_inter ig, Function.comp_def, ← image_image g p]
      exact image_mono hv
  · intro e f hef
    change range (g ∘ a e) ∩ range (g ∘ a f) ⊆ (g ∘ p) '' _
    rw [range_comp, range_comp, ← image_inter ig, Function.comp_def, ← image_image g p]
    exact image_mono (cross e f hef)

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def lift (x : Plane) : Space := WithLp.toLp 2 ![x 0, x 1, (1 : ℝ)]

lemma lift_cont : Continuous lift := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      (f := fun x : Plane => ![x 0, x 1, (1 : ℝ)])
  apply continuous_pi
  intro i
  fin_cases i
  · exact PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0
  · exact PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1
  · exact continuous_const

lemma pos (x : Plane) : 0 < ‖lift x‖ := by
  apply norm_pos_iff.mpr
  intro h
  have one : (1 : ℝ) = 0 := congrArg (fun u : Space => u 2) h
  exact one_ne_zero one

noncomputable def north (x : Plane) : Sphere :=
  ⟨‖lift x‖⁻¹ • lift x, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (pos x)), inv_mul_cancel₀ (pos x).ne']⟩

lemma north_cont : Continuous north := by
  exact ((lift_cont.norm.inv₀ (fun x => (pos x).ne')).smul lift_cont).subtype_mk _

lemma last (x : Plane) : (north x : Space) 2 = ‖lift x‖⁻¹ := by
  change ‖lift x‖⁻¹ * (1 : ℝ) = _
  exact mul_one _

noncomputable def chart (x : Plane) : ProjectivePlane := Quotient.mk antipodal (north x)

theorem chart_cont : Continuous chart :=
  (continuous_quotient_mk' (s := antipodal)).comp north_cont

theorem chart_inj : Function.Injective chart := by
  intro x y he
  have h : (north x : Space) = north y ∨ (north x : Space) = -(north y : Space) :=
    Quotient.exact he
  rcases h with h | h
  · have eq := congrArg (fun u : Space => u 2) h
    change (north x : Space) 2 = (north y : Space) 2 at eq
    rw [last, last] at eq
    change ‖lift x‖⁻¹ • lift x = ‖lift y‖⁻¹ • lift y at h
    rw [eq] at h
    have e : lift x = lift y := smul_right_injective Space (inv_pos.mpr (pos y)).ne' h
    ext i
    fin_cases i
    · exact congrArg (fun u : Space => u 0) e
    · exact congrArg (fun u : Space => u 1) e
  · have eq : (north x : Space) 2 = -((north y : Space) 2) :=
      congrArg (fun u : Space => u 2) h
    rw [last, last] at eq
    exact ((inv_pos.mpr (pos x)).ne' (by linarith [inv_pos.mpr (pos y), inv_pos.mpr (pos x)])).elim

end AffineDrawing

theorem OMA.solution :
    OMA.R_wp_negami_s_conjecture_on_projective_plane_embeddings_of_graphs_with_planar_covers_R3.H1 := by
  intro V _ G
  exact AffineDrawing.transfer AffineDrawing.chart AffineDrawing.chart_cont AffineDrawing.chart_inj
