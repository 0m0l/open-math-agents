import OMAStatements.S_mo_84954

namespace OMA.P_mo_84954
open OMA.S_mo_84954

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem var_eq (Γ : E → Symbols E) (x v : E) (hΓ : DifferentiableAt ℝ Γ x) (p q : E × E) :
    variation Γ x v p q = -(fderiv ℝ Γ x p.1 q.1 v + Γ x q.1 (p.2 - Γ x p.1 v)) := by
  unfold variation
  set w := p.2 - Γ x p.1 v
  have h1 : HasDerivAt (fun t : ℝ => x + t • p.1) ((1 : ℝ) • p.1) 0 :=
    ((hasDerivAt_id (0 : ℝ)).smul_const p.1).const_add x
  have hF : HasFDerivAt Γ (fderiv ℝ Γ x) (x + (0 : ℝ) • p.1) := by
    simpa using hΓ.hasFDerivAt
  have h2 : HasDerivAt (fun t : ℝ => Γ (x + t • p.1)) (fderiv ℝ Γ x ((1 : ℝ) • p.1)) 0 := by
    exact HasFDerivAt.comp_hasDerivAt (l := Γ) (l' := fderiv ℝ Γ x) (0 : ℝ) hF h1
  have h3 := h2.clm_apply (hasDerivAt_const (0 : ℝ) q.1)
  have h4 : HasDerivAt (fun t : ℝ => v + t • w) ((1 : ℝ) • w) 0 :=
    ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
  have h5 := h3.clm_apply h4
  have h6 := h5.const_sub q.2
  rw [h6.deriv]
  simp

theorem bracket_eq (Γ : E → Symbols E) (x v : E) (hΓ : DifferentiableAt ℝ Γ x)
    (p q : E × E) :
    bracket Γ x v p q = (0, -curvature Γ x p.1 q.1 v - Γ x q.1 p.2 + Γ x p.1 q.2) := by
  unfold bracket curvature
  rw [var_eq Γ x v hΓ, var_eq Γ x v hΓ]
  simp only [map_sub, Prod.mk.injEq, true_and]
  abel

end OMA.P_mo_84954

open OMA.S_mo_84954 OMA.P_mo_84954 in
/-- The horizontal/vertical bracket has vertical part -R(X,Y)v - Γ(Y)A + Γ(X)B; plugging in J the Nijenhuis tensor becomes (R(A,Y)v + R(X,B)v, R(X,Y)v - R(A,B)v) by symmetry of Γ, which vanishes for all inputs iff R does. -/
theorem OMA.solution : type_of% @OMA.S_mo_84954.main := by
  intro E _ _ Γ x hΓ hs
  have hn : ∀ v p q, nij Γ x v p q =
      (curvature Γ x p.2 q.1 v + curvature Γ x p.1 q.2 v,
        curvature Γ x p.1 q.1 v - curvature Γ x p.2 q.2 v) := by
    intro v p q
    unfold nij J
    simp only [bracket_eq Γ x v hΓ]
    have hneg : ∀ a b, curvature Γ x (-a) b v = -curvature Γ x a b v := by
      intro a b; unfold curvature; simp only [map_neg, neg_apply]; abel
    have hneg2 : ∀ a b, curvature Γ x a (-b) v = -curvature Γ x a b v := by
      intro a b; unfold curvature; simp only [map_neg, neg_apply]; abel
    simp only [hneg, hneg2, map_neg, neg_apply, neg_neg]
    rw [hs p.2 q.2, hs q.2 p.2, hs q.1 p.1, hs p.2 q.1, hs q.2 p.1]
    ext <;> simp <;> abel
  constructor
  · intro h X Y v
    have := congrArg Prod.snd (h v (X, 0) (Y, 0))
    rw [hn] at this
    have h0 : curvature Γ x 0 0 v = 0 := by unfold curvature; simp
    simpa [h0] using this
  · intro h v p q
    rw [hn, h, h, h, h]
    simp
