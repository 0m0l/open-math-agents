import OMAStatements.S_mo_476361
import Mathlib

namespace P476361

theorem surj {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (φ : WeakDual ℝ (StrongDual ℝ H)) :
    φ ∈ Set.range (NormedSpace.inclusionInDoubleDualWeak ℝ H) := by
  let φ' : StrongDual ℝ H →L[ℝ] ℝ := φ
  let ψ : H →L[ℝ] ℝ := LinearMap.mkContinuous
    { toFun := fun y => φ' (InnerProductSpace.toDual ℝ H y)
      map_add' := fun x y => by simp
      map_smul' := fun c y => by simp }
    ‖φ'‖ (fun y => by
      calc ‖φ' (InnerProductSpace.toDual ℝ H y)‖
          ≤ ‖φ'‖ * ‖InnerProductSpace.toDual ℝ H y‖ := φ'.le_opNorm _
        _ = ‖φ'‖ * ‖y‖ := by rw [LinearIsometryEquiv.norm_map])
  refine ⟨toWeakSpace ℝ H ((InnerProductSpace.toDual ℝ H).symm ψ), ?_⟩
  apply DFunLike.ext
  intro f
  show (f : H →L[ℝ] ℝ) ((InnerProductSpace.toDual ℝ H).symm ψ) = φ' f
  have hf : f = InnerProductSpace.toDual ℝ H ((InnerProductSpace.toDual ℝ H).symm f) := by simp
  conv_lhs => rw [hf]
  rw [InnerProductSpace.toDual_apply_apply, real_inner_comm, InnerProductSpace.toDual_symm_apply]
  simp [ψ, φ']

end P476361

open MeasureTheory Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_476361.main := by
  intro X _ μ _ p Y hY hYc
  set S0 : Set (Lp (EuclideanSpace ℝ (Fin p)) 2 μ) := {f | ∀ᵐ x ∂μ, f x ∈ Y} with hS0
  have hconv : Convex ℝ S0 := by
    intro f hf g hg a b ha hb hab
    have h1 := Lp.coeFn_add (a • f) (b • g)
    have h2 := Lp.coeFn_smul a f
    have h3 := Lp.coeFn_smul b g
    show ∀ᵐ x ∂μ, (a • f + b • g) x ∈ Y
    filter_upwards [hf, hg, h1, h2, h3] with x hfx hgx e1 e2 e3
    rw [e1, Pi.add_apply, e2, e3, Pi.smul_apply, Pi.smul_apply]
    exact hYc hfx hgx ha hb hab
  have hclosed : IsClosed S0 := by
    apply isClosed_of_closure_subset
    intro f hf
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hf
    obtain ⟨ns, -, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
    have hall : ∀ᵐ x ∂μ, ∀ i, (u (ns i)) x ∈ Y := ae_all_iff.mpr (fun i => hu (ns i))
    show ∀ᵐ x ∂μ, f x ∈ Y
    filter_upwards [hae, hall] with x hx hxY
    exact hY.isClosed.mem_of_tendsto hx (Eventually.of_forall hxY)
  obtain ⟨R, hR⟩ := hY.isBounded.exists_norm_le
  have hbdd : Bornology.IsBounded S0 := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨measureUnivNNReal μ ^ (2 : ENNReal).toReal⁻¹ * max R 0, fun f hf => ?_⟩
    apply Lp.norm_le_of_ae_bound (le_max_right _ _)
    filter_upwards [hf] with x hx
    exact (hR _ hx).trans (le_max_left _ _)
  have hwclosed : closure (toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin p)) 2 μ) '' S0) =
      toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin p)) 2 μ) '' S0 := by
    rw [← hconv.toWeakSpace_closure ℝ, hclosed.closure_eq]
  rw [← hwclosed]
  apply NormedSpace.isCompact_closure_of_isBounded ℝ (Lp (EuclideanSpace ℝ (Fin p)) 2 μ)
  · rw [(toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin p)) 2 μ)).injective.preimage_image]
    exact hbdd
  · intro φ _
    exact P476361.surj φ
