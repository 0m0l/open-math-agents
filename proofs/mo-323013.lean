import OMAStatements.S_mo_323013
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_323013.main := by
  intro L _ _ _ _ f
  let K := killingForm ℝ L
  have nd := LieAlgebra.IsKilling.killingForm_nondegenerate ℝ L
  obtain ⟨x,hx⟩ := (K.toDual nd).surjective f
  change K x = f at hx
  refine ⟨x,hx,?_⟩
  let A := LieAlgebra.ad ℝ L x
  let T := LinearMap.range A
  let p := A.rangeRestrict
  have sur : Function.Surjective p := by
    rintro ⟨v,a,ha⟩
    exact ⟨a, Subtype.ext ha⟩
  obtain ⟨s,hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr sur)
  have secn (v : T) : p (s v) = v := LinearMap.congr_fun hs v
  let w := K.compl₁₂ T.subtype s
  have inv (a b c : L) : K ⁅a,b⁆ c = K a ⁅b,c⁆ := LieModule.traceForm_apply_lie_apply ℝ L L a b c
  have skew (a b : L) : K ⁅x,a⁆ b = -K a ⁅x,b⁆ := by
    rw [← lie_skew x a, map_neg, LinearMap.neg_apply, inv]
  have form (a b : L) : w (p a) (p b) = K x ⁅a,b⁆ := by
    change K ⁅x,a⁆ (s (p b)) = K x ⁅a,b⁆
    have hb : ⁅x,s (p b)⁆ = ⁅x,b⁆ := congrArg Subtype.val (secn (p b))
    rw [← inv, skew, hb, ← skew]
  refine ⟨w, ?_, ⟨?_,?_⟩, ?_⟩
  · intro v
    obtain ⟨a,rfl⟩ := sur v
    simp [form]
  · intro v hv
    obtain ⟨a,rfl⟩ := sur v
    apply Subtype.ext
    change ⁅x,a⁆ = 0
    apply nd.1
    intro b
    rw [inv, ← form]
    exact hv (p b)
  · intro v hv
    obtain ⟨b,rfl⟩ := sur v
    apply Subtype.ext
    change ⁅x,b⁆ = 0
    apply nd.2
    intro a
    have hz := hv (p a)
    rw [form, ← inv, skew] at hz
    simpa using hz
  · intro a b
    rw [← hx]
    exact ⟨form a b, (inv x a b).symm⟩
