import OMAStatements.S_mo_503256

open OMA.S_mo_503256
open Set Function Filter unitInterval
open scoped Topology

namespace OMA.P_mo_503256

noncomputable def p (z : ℂ) : Base := ⟨Complex.exp z, Complex.exp_ne_zero z⟩

lemma cp : Continuous p := Complex.continuous_exp.subtype_mk _

lemma cb : ConnectedSpace Base := by
  apply Function.Surjective.connectedSpace (f := p) _ cp
  intro b
  exact ⟨Complex.log b, Subtype.ext (Complex.exp_log b.2)⟩

lemma cf : ConnectedSpace Fib := by
  let U : Set ℂ := {z | z.re < 0}
  have hu : Convex ℝ U := convex_halfSpace_lt Complex.reLm.isLinear 0
  haveI : ConnectedSpace U := isConnected_iff_connectedSpace.mp
    (hu.isConnected ⟨-1, by norm_num [U]⟩)
  let f : U → Fib := fun z => ⟨Complex.exp z, Complex.exp_ne_zero _, by
    rw [Complex.norm_exp]
    exact Real.exp_lt_one_iff.mpr z.2⟩
  apply Function.Surjective.connectedSpace (f := f) _ ((Complex.continuous_exp.comp continuous_subtype_val).subtype_mk _)
  intro w
  refine ⟨⟨Complex.log w, ?_⟩, Subtype.ext (Complex.exp_log w.2.1)⟩
  exact (Complex.log_re _).trans_lt (Real.log_neg (norm_pos_iff.mpr w.2.1) w.2.2)

lemma denpos (b : Base) : 0 < 2 * ‖(b : ℂ)‖ := by
  exact mul_pos (by norm_num) (norm_pos_iff.mpr b.2)

noncomputable def radial (b : Base) : Fib := ⟨(b : ℂ) / ((2 * ‖(b : ℂ)‖ : ℝ) : ℂ),
  div_ne_zero b.2 (by exact_mod_cast (denpos b).ne'), by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (denpos b)]
    exact (div_lt_one (denpos b)).2 (by have := norm_pos_iff.mpr b.2; linarith)⟩

lemma cr : Continuous radial := by
  apply Continuous.subtype_mk
  exact continuous_subtype_val.div (by fun_prop) (fun b => by exact_mod_cast (denpos b).ne')

noncomputable def sigmaR : C(Base, Tot) := ⟨fun b => (b, radial b), continuous_id.prodMk cr⟩

lemma holo_const (sct : C(Base, Tot)) (h : IsHolomorphicSection sct) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ b : Base, ((sct b).2 : ℂ) = c := by
  classical
  obtain ⟨_, s, hs, he⟩ := h
  have hh (z : ℂ) (hz : z ≠ 0) : ‖s z‖ < 1 := by
    rw [← he ⟨z, hz⟩]
    exact (sct ⟨z, hz⟩).2.2.2
  have hb : BddAbove (norm ∘ s '' ((Set.univ : Set ℂ) \ {0})) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact (hh z hz.2).le
  let g := update s 0 (limUnder (𝓝[≠] (0 : ℂ)) s)
  have hg : Differentiable ℂ g := differentiableOn_univ.mp
    (Complex.differentiableOn_update_limUnder_of_bddAbove Filter.univ_mem (by rw [← Set.compl_eq_univ_sdiff]; exact hs) hb)
  have hgb : Bornology.IsBounded (range g) := by
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨max 1 ‖g 0‖, ?_⟩
    rintro _ ⟨z, rfl⟩
    by_cases hz : z = 0
    · subst z
      exact le_max_right _ _
    · exact ((by simpa [g, update_of_ne hz] using (hh z hz).le : ‖g z‖ ≤ 1)).trans (le_max_left _ _)
  obtain ⟨c, hc⟩ := hg.exists_const_forall_eq_of_bounded hgb
  have hh' (b : Base) : ((sct b).2 : ℂ) = c := by
    rw [he]
    simpa [g, update_of_ne b.2] using hc (b : ℂ)
  exact ⟨c, hh' ⟨1, one_ne_zero⟩ ▸ (sct ⟨1, one_ne_zero⟩).2.2.1, hh'⟩

lemma no_log (g : Base → ℂ) (hg : Continuous g)
    (he : ∀ b : Base, Complex.exp (g b) = b) : False := by
  let G : ℂ → ℂ := fun z => g (p z) - g (p 0)
  have hG : Continuous G := (hg.comp cp).sub continuous_const
  have hEq : p ∘ G = p ∘ id := by
    funext z
    apply Subtype.ext
    simp [p, G, Complex.exp_sub, he]
  have hid : G = id := Complex.isCoveringMap_exp.eq_of_comp_eq hG continuous_id hEq 0 (by simp [G])
  let t : ℂ := 2 * Real.pi * Complex.I
  have ht : p t = p 0 := Subtype.ext (by simp [p, t, Complex.exp_two_pi_mul_I])
  have hzero : t = 0 := by
    have h := congrFun hid t
    simpa [G, ht] using h.symm
  exact (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero) hzero

lemma obstruction (sct : C(Base, Tot)) (h : IsHolomorphicSection sct) :
    ¬ sigmaR.Homotopic sct := by
  obtain ⟨c, hc, hconst⟩ := holo_const sct h
  rintro ⟨H⟩
  let H' : C(I × Base, Base) :=
    ⟨fun x => ⟨((H.symm x).2 : ℂ), (H.symm x).2.2.1⟩,
      (continuous_subtype_val.comp (continuous_snd.comp (map_continuous H.symm))).subtype_mk _⟩
  let f : C(Base, ℂ) := ContinuousMap.const Base (Complex.log c)
  have h0 (b : Base) : H' (0,b) = p (f b) := by
    apply Subtype.ext
    change ((H.symm (0,b)).2 : ℂ) = Complex.exp (Complex.log c)
    rw [H.symm.apply_zero, hconst, Complex.exp_log hc]
  let L := Complex.isCoveringMap_exp.liftHomotopy H' f h0
  have hL (b : Base) : Complex.exp (L (1,b)) = (radial b : ℂ) := by
    have h' := congrArg Subtype.val (congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts H' f h0) (1,b))
    change Complex.exp (L (1,b)) = ((H.symm (1,b)).2 : ℂ) at h'
    rw [H.symm.apply_one] at h'
    exact h'
  let g : Base → ℂ := fun b => L (1,b) + (Real.log (2 * ‖(b : ℂ)‖) : ℂ)
  apply no_log g
  · apply Continuous.add (L.continuous.comp (continuous_const.prodMk continuous_id))
    exact Complex.continuous_ofReal.comp (Continuous.log (by fun_prop) (fun b => (denpos b).ne'))
  · intro b
    change Complex.exp (L (1,b) + (Real.log (2 * ‖(b : ℂ)‖) : ℂ)) = _
    rw [Complex.exp_add, hL, ← Complex.ofReal_exp, Real.exp_log (denpos b)]
    exact div_mul_cancel₀ _ (by exact_mod_cast (denpos b).ne')

end OMA.P_mo_503256

open OMA.P_mo_503256

theorem OMA.solution : type_of% @OMA.S_mo_503256.main := by
  haveI := cb
  haveI := cf
  let w : Fib := radial ⟨1, one_ne_zero⟩
  let sct : C(Base, Tot) := ⟨fun b => (b, w), continuous_id.prodMk continuous_const⟩
  exact ⟨cb, inferInstance, ⟨sct, fun _ => rfl, fun _ => (w : ℂ), differentiableOn_const _, fun _ => rfl⟩,
    sigmaR, fun _ => rfl, obstruction⟩
