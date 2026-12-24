import OMAStatements.S_mo_340171

open OMA.S_mo_340171
open scoped Matrix.Norms.Elementwise ContDiff NNReal

namespace OMA.P_mo_340171

open Matrix BigOperators

abbrev J := Index 3 0
abbrev V := J → ℂ

lemma cardJ : Fintype.card J = 3 := by simp

lemma empty_flag : IsParabolicWithRadical (⊤ : Subgroup (SO 3 0)) ⊥ := by
  refine ⟨∅, by simp, by simp, by simp, by simp, ?_⟩
  intro g
  constructor
  · intro hg
    have he : g = 1 := by simpa using hg
    subst g
    refine ⟨Subgroup.mem_top _, ?_⟩
    intro A ha B hb hab hno x hx
    have hA : A = {0} ∨ A = Set.univ := by simpa [completedFlag] using ha
    rcases hA with rfl | rfl <;> simp [act]
  · intro hg
    have h := hg.2 ({0} : Set (RealVectors 3 0)) (by simp [completedFlag])
      Set.univ (by simp [completedFlag]) ?_ ?_
    · have he : act g = 1 := by
        ext x i
        have hx := h x (Set.mem_univ x)
        have hx' : act g x = x := sub_eq_zero.mp (Set.mem_singleton_iff.mp hx)
        exact congrFun hx' i
      exact Subgroup.mem_bot.mpr (Subtype.ext (Matrix.SpecialLinearGroup.toLin'_injective (by simpa [act] using he)))
    · exact Set.ssubset_univ_iff.mpr (by simp)
    · simp [completedFlag]

def rep : Representation ℂ (SO 3 0) V :=
  LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
    (Matrix.SpecialLinearGroup.toLin'.comp
      ((Matrix.SpecialLinearGroup.map Complex.ofRealHom).comp (SO 3 0).subtype))

lemma rep_apply (g : SO 3 0) (v : V) (i : J) :
    rep g v i = ∑ j, (matrix g i j : ℂ) * v j := rfl

lemma form_eq (x y : RealVectors 3 0) : form 3 0 x y = ∑ i : J, x i * y i := by
  simp [form, Fintype.sum_sum_type]

def d (i j : J) : ℝ := if j = i then 1 else -1

def flip (i : J) : SO 3 0 := by
  refine ⟨⟨diagonal (d i), ?_⟩, ?_⟩
  · rw [det_diagonal]
    cases i with
    | inl i => fin_cases i <;> norm_num [d, Fintype.prod_sum_type, Fin.prod_univ_three] <;> decide
    | inr i => exact Fin.elim0 i
  · intro x y
    change form 3 0 (diagonal (d i) *ᵥ x) (diagonal (d i) *ᵥ y) = form 3 0 x y
    simp only [form_eq, Matrix.mulVec_diagonal]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : j = i <;> simp [d, h]

lemma flip_apply (i : J) (x : V) (j : J) :
    rep (flip i) x j = (if j = i then 1 else -1) * x j := by
  change (((diagonal (d i)).map Complex.ofReal) *ᵥ x) j = _
  rw [diagonal_map Complex.ofReal_zero]
  by_cases h : j = i <;> simp [d, h, Matrix.mulVec_diagonal]

def perm (s : Equiv.Perm J) (hs : Equiv.Perm.sign s = 1) : SO 3 0 := by
  refine ⟨⟨s.permMatrix ℝ, by simp [hs]⟩, ?_⟩
  intro x y
  change form 3 0 (s.permMatrix ℝ *ᵥ x) (s.permMatrix ℝ *ᵥ y) = form 3 0 x y
  simp only [form_eq, Matrix.permMatrix_mulVec, Function.comp_apply]
  exact Equiv.sum_comp s (fun i => x i * y i)

lemma perm_apply (s : Equiv.Perm J) (hs : Equiv.Perm.sign s = 1) (v : V) :
    rep (perm s hs) v = v ∘ s := by
  change ((s.permMatrix ℝ).map Complex.ofReal) *ᵥ v = _
  rw [show ((s.permMatrix ℝ).map Complex.ofReal) = s.permMatrix ℂ by
    ext i j
    simp [PEquiv.toMatrix_apply, apply_ite]]
  exact Matrix.permMatrix_mulVec (σ := s)

lemma irred : TopologicallyIrreducible rep := by
  refine ⟨inferInstance, ?_⟩
  intro W _ hW
  by_cases h : W = ⊥
  · exact Or.inl h
  right
  obtain ⟨x, hx, hxn⟩ := W.ne_bot_iff.mp h
  obtain ⟨i, hi⟩ : ∃ i : J, x i ≠ 0 := by
    by_contra! hh
    exact hxn (funext hh)
  have e : Pi.single i (1 : ℂ) ∈ W := by
    have H := W.smul_mem ((2 * x i)⁻¹) (W.add_mem hx (hW (flip i) x hx))
    convert H using 1
    ext j
    by_cases hj : j = i
    · subst j
      simp [flip_apply, hi, Pi.single_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
    · simp [flip_apply, hj, Pi.single_apply, Pi.smul_apply, smul_eq_mul]
  have all : ∀ j : J, Pi.single j (1 : ℂ) ∈ W := by
    intro j
    by_cases hij : i = j
    · simpa [← hij] using e
    have ⟨k, hki, hkj⟩ : ∃ k : J, k ≠ i ∧ k ≠ j := by
      fin_cases i <;> fin_cases j <;> decide
    let s : Equiv.Perm J := Equiv.swap j i * Equiv.swap i k
    have hs : Equiv.Perm.sign s = 1 := by
      simp [s, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (Ne.symm hij), Equiv.Perm.sign_swap (Ne.symm hki)]
    have hsj : s j = i := by
      simp [s, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (Ne.symm hij) (Ne.symm hkj)]
    have H := hW (perm s hs) _ e
    rw [perm_apply] at H
    convert H using 1
    ext l
    have he : s l = i ↔ l = j := by rw [← hsj, s.injective.eq_iff]
    simp [Function.comp_apply, Pi.single_apply, he]
  apply top_unique
  intro v _
  rw [← Finset.univ_sum_single v]
  apply W.sum_mem
  intro j _
  convert W.smul_mem (v j) (all j) using 1
  ext l
  by_cases h : l = j <;> simp [Pi.smul_apply, Pi.single_apply, smul_eq_mul, h]

lemma rep_cont : Continuous (fun z : SO 3 0 × V => rep z.1 z.2) := by
  apply continuous_pi
  intro i
  simp only [rep_apply]
  unfold matrix
  fun_prop

lemma rep_smooth : Smooth rep := by
  intro v l g
  refine ⟨fun A => l (fun i => ∑ j, (A i j : ℂ) * v j), ?_, ?_⟩
  · apply (l.restrictScalars ℝ).contDiff.comp
    apply contDiff_pi.mpr
    intro i
    apply ContDiff.sum
    intro j _
    apply ContDiff.mul _ contDiff_const
    exact Complex.ofRealCLM.contDiff.comp ((contDiff_pi.mp (contDiff_pi.mp contDiff_id i)) j)
  · exact Filter.Eventually.of_forall (fun h => congrArg l (funext fun i => (rep_apply h v i).symm))

lemma rep_growth : ModerateGrowth rep := by
  intro s hs
  obtain ⟨C, hC, hbound⟩ := s.bound_of_continuous_normedSpace hs
  let c : ℝ≥0 := ⟨3 * C, by positivity⟩
  refine ⟨c • normSeminorm ℂ V, 1, ?_, ?_⟩
  · change Continuous (fun x : V => (3 * C) * ‖x‖)
    fun_prop
  · intro g x
    have hnorm : ‖rep g x‖ ≤ 3 * ‖matrix g‖ * ‖x‖ := by
      apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      intro i
      rw [rep_apply]
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _j : J, ‖matrix g‖ * ‖x‖ := by
          apply Finset.sum_le_sum
          intro j _
          rw [norm_mul, Complex.norm_real]
          exact mul_le_mul (le_trans (norm_le_pi_norm (matrix g i) j) (norm_le_pi_norm (matrix g) i))
            (norm_le_pi_norm x j) (norm_nonneg _) (norm_nonneg _)
        _ = _ := by simp [cardJ]; ring
    change s (rep g x) ≤ (1 + ‖matrix g‖ + ‖matrix g⁻¹‖) ^ 1 * ((3 * C) * ‖x‖)
    calc
      _ ≤ C * ‖rep g x‖ := hbound _
      _ ≤ C * (3 * ‖matrix g‖ * ‖x‖) := mul_le_mul_of_nonneg_left hnorm hC.le
      _ ≤ _ := by
        rw [pow_one]
        have H : ‖matrix g‖ ≤ 1 + ‖matrix g‖ + ‖matrix g⁻¹‖ := by linarith [norm_nonneg (matrix g⁻¹)]
        nlinarith [mul_le_mul_of_nonneg_right H (show 0 ≤ 3 * C * ‖x‖ by positivity)]

universe u

abbrev L := ULift.{u} V

noncomputable def e : L.{u} ≃L[ℂ] V := ContinuousLinearEquiv.ulift

noncomputable def liftRep : Representation ℂ (SO 3 0) L.{u} :=
  e.{u}.symm.toLinearEquiv.conjRingEquiv.toMonoidHom.comp rep

lemma lift_apply (g : SO 3 0) (v : L.{u}) : liftRep g v = ULift.up (rep g v.down) := rfl

set_option maxHeartbeats 1000000 in
lemma lift_cont : Continuous (fun z : SO 3 0 × L.{u} => liftRep z.1 z.2) := by
  simp only [lift_apply]
  have hp : Continuous (fun z : SO 3 0 × L.{u} => rep z.1 z.2.down) := by
    apply continuous_pi
    intro i
    simp only [rep_apply]
    unfold matrix
    fun_prop
  exact Continuous.comp' (g := fun x : V => (ULift.up x : L.{u}))
    (f := fun z : SO 3 0 × L.{u} => rep z.1 z.2.down) continuous_uliftUp hp

lemma lift_smooth : Smooth liftRep.{u} := by
  intro v l g
  exact rep_smooth v.down (l.comp e.{u}.symm.toContinuousLinearMap) g

lemma lift_growth : ModerateGrowth liftRep.{u} := by
  intro s hs
  obtain ⟨t, d, ht, hb⟩ := rep_growth (s.comp e.{u}.symm.toLinearEquiv.toLinearMap)
    (hs.comp e.{u}.symm.continuous)
  exact ⟨t.comp e.{u}.toLinearEquiv.toLinearMap, d, ht.comp e.{u}.continuous,
    fun g v => hb g v.down⟩

lemma lift_irred : TopologicallyIrreducible liftRep.{u} := by
  refine ⟨inferInstance, ?_⟩
  intro W hc hw
  let W' := W.comap e.{u}.symm.toLinearEquiv.toLinearMap
  have hw' : ∀ g x, x ∈ W' → rep g x ∈ W' := fun g x hx => hw g (ULift.up x) hx
  rcases irred.2 W' (hc.preimage continuous_uliftUp) hw' with h | h
  · left
    apply W.eq_bot_iff.mpr
    intro x hx
    have hx' : x.down ∈ W' := hx
    rw [h] at hx'
    exact ULift.ext _ _ ((Submodule.mem_bot ℂ).mp hx')
  · right
    apply top_unique
    intro x _
    change x.down ∈ W'
    rw [h]
    trivial

end OMA.P_mo_340171

open OMA.P_mo_340171

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_340171.main) := by
  intro h
  have hg := h 3 0 ⊤ ⊥ empty_flag
  have hr := hg L (by
    refine ⟨fun _ => normSeminorm ℂ L, ?_⟩
    rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf, iInf_const, coe_normSeminorm,
      comap_norm_nhds_zero]) liftRep lift_cont lift_smooth lift_growth (by intro k σ _ _; infer_instance) lift_irred
  have ht : ∀ (π : Representation ℂ (SO 3 0) L), invariantFunctionals (⊥ : Subgroup (SO 3 0)) π = ⊤ := by
    intro π
    ext l
    simp [invariantFunctionals]
  rw [ht, rank_top] at hr
  have hd := Module.finrank_le_of_rank_le hr
  rw [(e.arrowCongr (ContinuousLinearEquiv.refl ℂ ℂ)).toLinearEquiv.finrank_eq,
    (ContinuousLinearEquiv.piRing (𝕜 := ℂ) (E := ℂ) J).toLinearEquiv.finrank_eq,
    Module.finrank_pi, cardJ] at hd
  omega
