import OMAStatements.S_mo_453817

open OMA.S_mo_453817
open Filter Topology TopologicalSpace
open scoped InnerProductSpace ENNReal

universe v

namespace OMA.P_mo_453817

abbrev I := ULift.{v} ℕ

noncomputable abbrev X : Type v := lp (fun _ : I.{v} => ℂ) 2

def next (n : I.{v}) : I.{v} := ⟨n.down + 1⟩

lemma next_ne (n : I.{v}) : n ≠ next n := by
  intro h
  have hh := congrArg ULift.down h
  simp [next] at hh

noncomputable def b : HilbertBasis I.{v} ℂ X.{v} :=
  ⟨LinearIsometryEquiv.refl ℂ X.{v}⟩

lemma bn (n : I.{v}) : ‖b n‖ = 1 := b.orthonormal.1 n

lemma bx (n : I.{v}) : b n = lp.single 2 n (1 : ℂ) := by
  simpa [b] using b.repr_self n

lemma sep : SeparableSpace X.{v} := by
  have h := (Set.countable_range b.{v}).isSeparable.span (R := ℂ)
  have hc := h.closure
  change IsSeparable (↑(Submodule.span ℂ (Set.range b.{v})).topologicalClosure : Set X.{v}) at hc
  rw [b.{v}.dense_span] at hc
  exact isSeparable_univ_iff.mp hc

lemma shiftON : Orthonormal ℂ (fun n : I.{v} => b (next n)) :=
  b.orthonormal.comp next (by
    intro a c h
    have hh := congrArg ULift.down h
    apply ULift.ext
    simpa [next] using hh)

noncomputable def A : B X.{v} := shiftON.orthogonalFamily.linearIsometry.toContinuousLinearMap

lemma Ab (n : I.{v}) : A (b n) = b (next n) := by
  rw [bx]
  change shiftON.orthogonalFamily.linearIsometry (lp.single 2 n 1) = _
  rw [OrthogonalFamily.linearIsometry_apply_single, LinearIsometry.toSpanSingleton_apply, one_smul]

noncomputable def r (n : I.{v}) : X.{v} ≃ₗᵢ[ℂ] X.{v} :=
  (ℂ ∙ b n)ᗮ.reflection

lemma rform (n : I.{v}) (x : X.{v}) : r n x = x - 2 • lp.single 2 n (x n) := by
  rw [r, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, bn]
  simp only [Complex.ofReal_one, one_pow, div_one, neg_sub]
  have hi : ⟪b n, x⟫_ℂ = x n := by
    rw [bx, lp.inner_single_left]
    simp
  rw [hi, bx, ← lp.single_smul]
  simp

lemma rself (n : I.{v}) : r n (b n) = -b n := by
  exact Submodule.reflection_orthogonalComplement_singleton_eq_neg _

lemma rnext (n : I.{v}) : r n (b (next n)) = b (next n) := by
  rw [rform, bx (next n)]
  simp [lp.single_apply, next_ne n, Ne.symm (next_ne n)]

noncomputable def u (n : I.{v}) : U X.{v} := Unitary.linearIsometryEquiv.symm (r n)

lemma strongLim : @Tendsto I.{v} (U X.{v}) u cofinite (@nhds _ (strong X.{v}) 1) := by
  unfold strong
  rw [nhds_induced, tendsto_comap_iff]
  apply PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mpr
  intro x
  change Tendsto (fun n => r n x) cofinite (𝓝 x)
  have h := (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) x).summable.tendsto_cofinite_zero
  have h' := (tendsto_const_nhds (x := x)).sub (h.const_smul (2 : ℕ))
  simpa only [rform, smul_zero, sub_zero] using (h' : Tendsto _ cofinite (𝓝 (x - 2 • (0 : X.{v}))))

lemma evalU (n : I.{v}) : (project X.{v} (u n)).val A (b n) = -b (next n) := by
  change (Unitary.conjStarAlgAut ℂ _ (u n)) A (b n) = _
  rw [u, Unitary.conjStarAlgAut_symm_unitaryLinearIsometryEquiv,
    LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
  have hs : (r n).symm = r n := Submodule.reflection_symm
  rw [hs, rself, map_neg, Ab, map_neg, rnext]

lemma evalOne : (project X.{v} 1).val A = A := by
  change conjugation X.{v} 1 A = _
  simp

lemma gap (n : I.{v}) : 2 ≤ dist ((project X.{v} (u n)).val A) A := by
  rw [dist_eq_norm]
  have h := (((project X.{v} (u n)).val A) - A).le_opNorm (b n)
  rw [bn, mul_one, ContinuousLinearMap.sub_apply, evalU, Ab] at h
  have he : -b (next n) - b (next n) = -((2 : ℂ) • b (next n)) := by rw [two_smul]; abel
  rw [he, norm_neg, norm_smul, bn, mul_one] at h
  simpa using h

lemma notEq : pointNorm X.{v} ≠ quotientStrong X.{v} := by
  intro he
  letI : TopologicalSpace (U X.{v}) := strong X.{v}
  letI : TopologicalSpace (PU X.{v}) := pointNorm X.{v}
  have hp : Continuous[strong X.{v}, pointNorm X.{v}] (project X.{v}) := by
    rw [he]
    exact continuous_coinduced_rng
  have ha : Continuous[pointNorm X.{v}, inferInstance] (fun q : PU X.{v} => q.val A) :=
    continuous_iInf_dom (i := A) continuous_induced_dom
  have hc := ha.comp hp
  have ht := hc.continuousAt.tendsto.comp strongLim
  change Tendsto (fun n => (project X.{v} (u n)).val A) cofinite (𝓝 ((project X.{v} 1).val A)) at ht
  rw [evalOne, Metric.tendsto_nhds] at ht
  have hf := ht 1 (by norm_num)
  have hg : ∀ᶠ n : I.{v} in cofinite, False := hf.mono fun n hn => by linarith [gap n]
  exact hg.exists.choose_spec

end OMA.P_mo_453817

open OMA.P_mo_453817

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_453817.main) := by
  intro h
  exact notEq ((@h X _ _ _ sep).2.1)
