import OMAStatements.S_mo_371988

open OMA.S_mo_371988

namespace OMA.P_mo_371988

lemma primitive {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (A : E → E →L[ℝ] F) (hA : Differentiable ℝ A)
    (hs : ∀ x u v, fderiv ℝ A x u v = fderiv ℝ A x v u) :
    ∃ g : E → F, ∀ x, HasFDerivAt g (A x) x := by
  obtain ⟨g, hg⟩ := (convex_univ (𝕜 := ℝ) (E := E)).exists_forall_hasFDerivAt_of_fderiv_symmetric
    (s := Set.univ) isOpen_univ hA.differentiableOn (fun x _ u v => hs x u v)
  exact ⟨g, fun x => hg x (Set.mem_univ x)⟩

lemma smoothTwo {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E → F) (A : E → E →L[ℝ] F) (hA : ContDiff ℝ 1 A)
    (hg : ∀ x, HasFDerivAt g (A x) x) : ContDiff ℝ 2 g := by
  have heq : fderiv ℝ g = A := funext fun x => (hg x).fderiv
  have hc : ContDiff ℝ (1 + 1) g :=
    contDiff_succ_iff_fderiv.mpr ⟨fun x => (hg x).differentiableAt, by simp, heq ▸ hA⟩
  convert hc using 1 <;> norm_num

end OMA.P_mo_371988

open OMA.P_mo_371988

theorem OMA.solution : type_of% @OMA.S_mo_371988.main := by
  intro n Φ hΦ
  constructor
  · rintro ⟨f, hf, heq⟩
    have hg : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
    have he : fderiv ℝ (fderiv ℝ f) = Φ := funext heq
    have hg₂ : ContDiff ℝ 2 (fderiv ℝ f) :=
      smoothTwo _ Φ hΦ (fun x => heq x ▸ (hg.differentiable (by simp) x).hasFDerivAt)
    constructor
    · intro x u v
      rw [← heq x]
      exact hf.contDiffAt.isSymmSndFDerivAt (by simp) u v
    · intro x u v w
      rw [← he]
      have h := hg₂.contDiffAt (x := x) |>.isSymmSndFDerivAt (by simp) u v
      exact congrArg (fun L => L w) h
  · rintro ⟨hs, hd⟩
    obtain ⟨g, hg⟩ := primitive Φ (hΦ.differentiable (by simp))
      (fun x u v => ContinuousLinearMap.ext (hd x u v))
    have he : fderiv ℝ g = Φ := funext fun x => (hg x).fderiv
    obtain ⟨f, hf⟩ := primitive g (fun x => (hg x).differentiableAt)
      (fun x u v => by rw [he]; exact hs x u v)
    have hef : fderiv ℝ f = g := funext fun x => (hf x).fderiv
    have hg₂ := smoothTwo g Φ hΦ hg
    have hg₁ : ContDiff ℝ 1 g := hg₂.of_le (by norm_num)
    exact ⟨f, smoothTwo f g hg₁ hf, fun x => by rw [hef, he]⟩
