import OMAStatements.S_mo_70103
import Mathlib
-- Credit: @pankajarm

open scoped ContDiff

namespace OMA.X70103

open OMA.S_mo_70103 Real

noncomputable def rot (s : ℝ) (p : Space) : Space :=
  (p.1 * cos (s * |p.2.2|) - p.2.1 * sin (s * |p.2.2|),
   p.1 * sin (s * |p.2.2|) + p.2.1 * cos (s * |p.2.2|), p.2.2)

lemma rot_sq (s : ℝ) (p : Space) : squaredLength (rot s p) = squaredLength p := by
  unfold squaredLength rot
  have := sin_sq_add_cos_sq (s * |p.2.2|)
  simp only
  linear_combination (p.1 ^ 2 + p.2.1 ^ 2) * this

lemma rot_inv (s : ℝ) (p : Space) : rot (-s) (rot s p) = p := by
  have := sin_sq_add_cos_sq (s * |p.2.2|)
  obtain ⟨x, y, z⟩ := p
  simp only [rot, neg_mul, cos_neg, sin_neg]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · simp only
    linear_combination x * this
  · simp only
    linear_combination y * this

lemma rot_cont (s : ℝ) : Continuous (rot s) := by
  unfold rot; fun_prop

lemma rot_mem (s : ℝ) (p : sphere) : rot s p.1 ∈ sphere := by
  have := p.2; simp only [sphere, Set.mem_ofPred_eq] at this ⊢; rw [rot_sq]; exact this

noncomputable def hrot : sphere ≃ₜ sphere where
  toFun p := ⟨rot 1 p.1, rot_mem 1 p⟩
  invFun p := ⟨rot (-1) p.1, rot_mem (-1) p⟩
  left_inv p := Subtype.ext (rot_inv 1 p.1)
  right_inv p := Subtype.ext (by have := rot_inv (-1) p.1; rwa [neg_neg] at this)
  continuous_toFun := ((rot_cont 1).comp continuous_subtype_val).subtype_mk (rot_mem 1)
  continuous_invFun := ((rot_cont (-1)).comp continuous_subtype_val).subtype_mk (rot_mem (-1))

noncomputable def cv (z : ℝ) : Space := (√(1 - z ^ 2), 0, z)

lemma cv_sphere {z : ℝ} (hz : z ∈ Set.Ioo (-1 : ℝ) 1) : cv z ∈ sphere := by
  simp only [sphere, Set.mem_ofPred_eq, squaredLength, cv]
  obtain ⟨h1, h2⟩ := hz
  rw [sq_sqrt (by nlinarith)]
  ring

lemma sphere_ball {p : Space} (h : p ∈ sphere) : p ∈ ball := by
  simp only [sphere, ball, Set.mem_ofPred_eq] at h ⊢; exact h.le

theorem not_main' : ¬ (∀ h : sphere ≃ₜ sphere, ∃ F G : Space → Space,
    ContDiffOn ℝ ∞ F ball ∧ ContDiffOn ℝ ∞ G ball ∧
    Set.MapsTo F ball ball ∧ Set.MapsTo G ball ball ∧
    Set.LeftInvOn G F ball ∧ Set.RightInvOn G F ball ∧
    (∀ p : sphere, F p.1 = (h p).1)) := by
  intro H
  obtain ⟨F, G, hF, -, -, -, -, -, hFh⟩ := H hrot
  have hI : Set.Ioo (-1 : ℝ) 1 ∈ nhds (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  have hc : DifferentiableAt ℝ cv 0 := by
    unfold cv
    refine DifferentiableAt.prodMk ?_ (DifferentiableAt.prodMk (differentiableAt_const _)
      differentiableAt_id)
    exact (DifferentiableAt.sqrt (by fun_prop) (by norm_num))
  have h0 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by norm_num
  have hFd : DifferentiableWithinAt ℝ F ball (cv 0) :=
    (hF.differentiableOn (by simp)) _ (sphere_ball (cv_sphere h0))
  have hcomp : DifferentiableAt ℝ (F ∘ cv) 0 :=
    (hFd.comp 0 hc.differentiableWithinAt
      (fun z hz => sphere_ball (cv_sphere hz))).differentiableAt hI
  have hg : DifferentiableAt ℝ (fun z => (F (cv z)).2.1) 0 := hcomp.snd.fst
  have heq : (fun z => (F (cv z)).2.1) =ᶠ[nhds 0] fun z => √(1 - z ^ 2) * sin |z| := by
    filter_upwards [hI] with z hz
    rw [hFh ⟨cv z, cv_sphere hz⟩]
    simp [hrot, rot, cv]
  have hk : DifferentiableAt ℝ (fun z => (F (cv z)).2.1 / √(1 - z ^ 2)) 0 :=
    hg.div (DifferentiableAt.sqrt (by fun_prop) (by norm_num)) (by norm_num)
  have heq2 : (fun z => (F (cv z)).2.1 / √(1 - z ^ 2)) =ᶠ[nhds 0] fun z => sin |z| := by
    filter_upwards [hI, heq] with z hz hz2
    rw [hz2]
    have : √(1 - z ^ 2) ≠ 0 := by
      obtain ⟨h1, h2⟩ := hz
      exact (sqrt_pos.mpr (by nlinarith)).ne'
    field_simp
  have hs : DifferentiableAt ℝ (fun z => sin |z|) 0 := hk.congr_of_eventuallyEq heq2.symm
  have ha : DifferentiableAt ℝ (fun z => arcsin (sin |z|)) 0 :=
    (differentiableAt_arcsin.mpr (by simp)).comp 0 hs
  have heq3 : (fun z => arcsin (sin |z|)) =ᶠ[nhds 0] (abs : ℝ → ℝ) := by
    filter_upwards [hI] with z hz
    obtain ⟨h1, h2⟩ := hz
    have hp := pi_gt_three
    apply arcsin_sin
    · have := abs_nonneg z; linarith
    · have : |z| < 1 := abs_lt.mpr ⟨h1, h2⟩
      linarith
  exact not_differentiableAt_abs_zero (ha.congr_of_eventuallyEq heq3.symm)

end OMA.X70103

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_70103.main) := OMA.X70103.not_main'
