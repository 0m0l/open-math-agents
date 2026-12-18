import OMAStatements.S_mo_21598
import Mathlib

open OMA.S_mo_21598

private lemma posR (z : UnitCircle) : 0 ≤ 1 + z.val.re := by
  have h := Complex.abs_re_le_norm z.val
  rw [z.property] at h
  linarith [neg_abs_le z.val.re]
private lemma circleEq (z : UnitCircle) : z.val.re ^ 2 + z.val.im ^ 2 = 1 := by
  have h := Complex.sq_norm z.val
  rw [z.property] at h
  nlinarith [Complex.normSq_apply z.val]
private noncomputable def torMap (p : UnitCircle × UnitCircle) : Horn :=
  ⟨(↑(1 + p.1.val.re : ℝ) * p.2.val, p.1.val.im), by
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (posR p.1), p.2.property, mul_one]
    nlinarith [circleEq p.1]⟩
private lemma torKer (p q : UnitCircle × UnitCircle) : torMap p = torMap q ↔ collapse.r p q := by
  change _ ↔ p.1 = q.1 ∧ (_ ∨ _)
  constructor
  · intro h
    have a := congrArg (fun t : Horn => t.val.1) h
    have b := congrArg (fun t : Horn => t.val.2) h
    change (↑(1+p.1.val.re : ℝ) : ℂ)*p.2.val = ↑(1+q.1.val.re : ℝ)*q.2.val at a
    change p.1.val.im = q.1.val.im at b
    have n := congrArg norm a
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (posR _), p.2.property, q.2.property, mul_one] at n
    have e : p.1 = q.1 := Subtype.ext (Complex.ext (by linarith) b)
    refine ⟨e, ?_⟩
    by_cases hz : p.1.val.re = -1
    · exact Or.inl hz
    · right
      rw [← e] at a
      apply Subtype.ext
      exact mul_left_cancel₀ (by exact_mod_cast (show 1 + p.1.val.re ≠ 0 by intro hh; apply hz; linarith)) a
  · rintro ⟨e,h⟩
    apply Subtype.ext
    apply Prod.ext
    · change (↑(1+p.1.val.re : ℝ) : ℂ)*p.2.val = ↑(1+q.1.val.re : ℝ)*q.2.val
      rw [← e]
      rcases h with h|h <;> simp [h]
    · change p.1.val.im = q.1.val.im
      rw [e]
private lemma ontoTor : Function.Surjective torMap := by
  rintro ⟨⟨w,t⟩,ht⟩
  change (‖w‖ - 1)^2 + t^2 = 1 at ht
  let z : UnitCircle := ⟨⟨‖w‖-1,t⟩, by
    have hh := Complex.sq_norm (⟨‖w‖-1,t⟩ : ℂ)
    rw [Complex.normSq_apply] at hh
    dsimp at hh
    nlinarith [norm_nonneg (⟨‖w‖-1,t⟩ : ℂ)]⟩
  by_cases hw : w = 0
  · subst w
    refine ⟨(z, ⟨1,norm_one⟩), Subtype.ext (Prod.ext ?_ rfl)⟩
    simp [torMap,z]
  · refine ⟨(z, ⟨w / ↑‖w‖, by simp [hw]⟩), Subtype.ext (Prod.ext ?_ rfl)⟩
    change ↑(1+(‖w‖-1) : ℝ) * (w / (↑‖w‖ : ℂ)) = w
    rw [show 1+(‖w‖-1) = ‖w‖ by ring]
    field_simp [hw]

theorem OMA.solution : type_of% @OMA.S_mo_21598.main := by
  let : CompactSpace UnitCircle := isCompact_iff_compactSpace.mp (show IsCompact {z : ℂ | ‖z‖ = 1} from by simpa [Metric.sphere, dist_zero_right] using isCompact_sphere (0 : ℂ) 1)
  let f := Quotient.lift torMap (fun p q h => (torKer p q).2 h)
  have hc : Continuous f := continuous_quot_lift _ (by unfold torMap; fun_prop)
  have hi : Function.Injective f := by
    intro x y
    induction x using Quotient.inductionOn with | _ p =>
      induction y using Quotient.inductionOn with | _ q =>
        intro h
        exact Quotient.sound ((torKer p q).1 h)
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨p,h⟩ := ontoTor y
    exact ⟨Quotient.mk collapse p,h⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hi,hs⟩) hc⟩
