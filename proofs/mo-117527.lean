import OMAStatements.S_mo_117527
import Mathlib

namespace OMA.Aux117527

open OMA.S_mo_117527 Filter Topology Cardinal
open scoped Cardinal Topology

lemma dens_omega (Y : Type) [TopologicalSpace Y] [T1Space Y] [Infinite Y]
    [TopologicalSpace.SeparableSpace Y] : densityChar Y = ℵ₀ := by
  obtain ⟨s, hsc, hsd⟩ := TopologicalSpace.exists_countable_dense Y
  let S : Set Cardinal := {κ | ∃ t : Set Y, Dense t ∧ #t = κ}
  have hs : #s ∈ S := ⟨s, hsd, rfl⟩
  change sInf S = ℵ₀
  apply le_antisymm
  · exact (csInf_le (OrderBot.bddBelow _) hs).trans (Cardinal.le_aleph0_iff_set_countable.mpr hsc)
  · apply le_csInf ⟨_, hs⟩
    rintro c ⟨t,hd,rfl⟩
    by_contra! hh
    have ht : t.Finite := Cardinal.lt_aleph0_iff_subtype_finite.mp hh
    have : t = Set.univ := by rw [← ht.isClosed.closure_eq]; exact hd.closure_eq
    exact Set.infinite_univ (this ▸ ht)

lemma dual_dim (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] :
    Module.finrank ℝ (StrongDual ℝ Z) = Module.finrank ℝ Z := by
  exact (LinearMap.toContinuousLinearMap : Module.Dual ℝ Z ≃ₗ[ℝ] StrongDual ℝ Z).symm.finrank_eq.trans
    Subspace.dual_finrank_eq

lemma fd_refl (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] :
    IsReflexiveSpace Z := by
  let e : Module.Dual ℝ Z ≃ₗ[ℝ] StrongDual ℝ Z := LinearMap.toContinuousLinearMap
  let : FiniteDimensional ℝ (StrongDual ℝ Z) := e.finiteDimensional
  change Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z).toLinearMap
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank _).mp
  · exact (NormedSpace.inclusionInDoubleDualLi (𝕜 := ℝ) (E := Z)).injective
  · rw [dual_dim (StrongDual ℝ Z), dual_dim Z]

lemma sep_sat (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [SecondCountableTopology X] :
    IsStronglyReflexiveSaturated X := by
  intro Y hY
  by_cases h : Y = ⊥
  · subst Y
    exact ⟨⊥, le_rfl, hY, fd_refl _, rfl⟩
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  let Z := Submodule.span ℝ ({x} : Set X)
  have hZ : Z ≤ Y := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx)
  have hZx : x ∈ Z := Submodule.subset_span (Set.mem_singleton x)
  have hnZ : Nontrivial Z := ⟨⟨⟨x,hZx⟩, 0, fun eq => hne (congrArg Subtype.val eq)⟩⟩
  have hnY : Nontrivial Y := ⟨⟨⟨x,hx⟩, 0, fun eq => hne (congrArg Subtype.val eq)⟩⟩
  let : Infinite Y := Infinite.of_injective (fun t : ℝ => t • (⟨x,hx⟩ : Y))
    (smul_left_injective ℝ (fun eq => hne (congrArg Subtype.val eq)))
  let : Infinite Z := Infinite.of_injective (fun t : ℝ => t • (⟨x,hZx⟩ : Z))
    (smul_left_injective ℝ (fun eq => hne (congrArg Subtype.val eq)))
  exact ⟨Z,hZ,Z.closed_of_finiteDimensional,fd_refl _, (dens_omega Y).trans (dens_omega Z).symm⟩

abbrev Cantor := ℕ → Bool
abbrev Space := C(Cantor, ℝ)

lemma hasCode : Nonempty (Omega1 ↪ Cantor) := by
  change Cardinal.mk Omega1 ≤ Cardinal.mk (ℕ → Bool)
  unfold Omega1
  rw [Cardinal.mk_out, Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat, Cardinal.lift_id, Cardinal.lift_id]
  exact Cardinal.aleph_one_le_continuum

noncomputable def code : Omega1 ↪ Cantor := hasCode.some

noncomputable def distinguish (i j : Omega1) : ℕ := by
  classical
  exact if h : ∃ k, code i k ≠ code j k then h.choose else 0

lemma coord_ne {i j : Omega1} (h : i ≠ j) : code i (distinguish i j) ≠ code j (distinguish i j) := by
  classical
  have h' : ∃ k, code i k ≠ code j k := by
    by_contra! hn
    exact h (code.injective (funext hn))
  simpa [distinguish, h'] using h'.choose_spec

noncomputable def keys (s : Finset Omega1) : Finset ℕ := by
  classical
  exact (s ×ˢ s).image fun ij => distinguish ij.1 ij.2

def mask (s : Finset Omega1) (x : Cantor) (k : keys s) : Bool := x k.val

lemma mask_inj (s : Finset Omega1) {i j : Omega1} (hi : i ∈ s) (hj : j ∈ s)
    (h : mask s (code i) = mask s (code j)) : i=j := by
  classical
  by_contra ne
  have hk : distinguish i j ∈ keys s := Finset.mem_image.mpr
    ⟨(i,j),Finset.mem_product.mpr ⟨hi,hj⟩,rfl⟩
  exact coord_ne ne (congrFun h ⟨_,hk⟩)

noncomputable def pick (s : Finset Omega1) (w : keys s → Bool) : Option Omega1 := by
  classical
  exact if h : ∃ i ∈ s, mask s (code i)=w then some h.choose else none

lemma pick_code (s : Finset Omega1) (i : Omega1) (hi : i ∈ s) :
    pick s (mask s (code i)) = some i := by
  classical
  have h : ∃ j ∈ s, mask s (code j) = mask s (code i) := ⟨i,hi,rfl⟩
  simp only [pick, dif_pos h, Option.some.injEq]
  exact mask_inj s h.choose_spec.1 hi h.choose_spec.2

noncomputable def approx (f : ellInftyOmega1) (s : Finset Omega1) : Space where
  toFun x := ((pick s (mask s x)).map (fun i => f i)).getD 0
  continuous_toFun := by
    have h : Continuous (mask s) := continuous_pi fun k => continuous_apply k.val
    exact (continuous_of_discreteTopology (f := fun w : keys s → Bool =>
      ((pick s w).map (fun i => f i)).getD 0)).comp h

lemma approx_bound (f : ellInftyOmega1) (s : Finset Omega1) : ‖approx f s‖ ≤ ‖f‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro x
  change ‖((pick s (mask s x)).map _).getD 0‖ ≤ _
  cases pick s (mask s x) with
  | none => simp
  | some i => exact lp.norm_apply_le_norm ENNReal.top_ne_zero f i


lemma approx_add (f g : ellInftyOmega1) (s : Finset Omega1) :
    approx (f+g) s = approx f s + approx g s := by
  ext x
  simp only [ContinuousMap.add_apply, approx, ContinuousMap.coe_mk, lp.coeFn_add, Pi.add_apply]
  cases pick s (mask s x) <;> simp

lemma approx_smul (r : ℝ) (f : ellInftyOmega1) (s : Finset Omega1) :
    approx (r • f) s = r • approx f s := by
  ext x
  change ((pick s (mask s x)).map _).getD 0 = r * ((pick s (mask s x)).map _).getD 0
  cases pick s (mask s x) <;> simp

noncomputable def fine : Ultrafilter (Finset Omega1) := Ultrafilter.of atTop

noncomputable def pairVal (f : ellInftyOmega1) (g : StrongDual ℝ Space) : ℝ :=
  limUnder (fine : Filter _) fun s => g (approx f s)

lemma pair_lim (f : ellInftyOmega1) (g : StrongDual ℝ Space) :
    Tendsto (fun s => g (approx f s)) (fine : Filter _) (𝓝 (pairVal f g)) := by
  apply tendsto_nhds_limUnder
  let u := fun s : Finset Omega1 => g (approx f s)
  let b := ‖g‖ * ‖f‖
  have h (s) : |u s| ≤ b := (g.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (approx_bound f s) (norm_nonneg _))
  have hmem : Set.Icc (-b) b ∈ fine.map u := by
    change {s | u s ∈ Set.Icc (-b) b} ∈ (fine : Filter _)
    exact Filter.Eventually.of_forall fun s => abs_le.mp (h s)
  obtain ⟨z,_,hz⟩ := isCompact_Icc.ultrafilter_le_nhds' (fine.map u) hmem
  exact ⟨z,hz⟩

lemma pair_bound (f : ellInftyOmega1) (g : StrongDual ℝ Space) :
    ‖pairVal f g‖ ≤ ‖g‖*‖f‖ := by
  apply le_of_tendsto' (pair_lim f g).norm
  exact fun s => (g.le_opNorm _).trans (mul_le_mul_of_nonneg_left (approx_bound _ _) (norm_nonneg _))

noncomputable def image (f : ellInftyOmega1) : StrongDual ℝ (StrongDual ℝ Space) :=
  LinearMap.mkContinuous
    { toFun := pairVal f
      map_add' := fun g h => by
        exact (show Tendsto (fun s => (g+h) (approx f s)) (fine : Filter _)
          (𝓝 (pairVal f g + pairVal f h)) from (pair_lim f g).add (pair_lim f h)).limUnder_eq
      map_smul' := fun r g => by
        exact (show Tendsto (fun s => (r • g) (approx f s)) (fine : Filter _)
          (𝓝 (r • pairVal f g)) from (pair_lim f g).const_smul r).limUnder_eq }
    ‖f‖ (fun g => by change ‖pairVal f g‖ ≤ ‖f‖*‖g‖; rw [mul_comm]; exact pair_bound f g)

abbrev TestDual := StrongDual ℝ Space

noncomputable instance : NormedAddCommGroup TestDual :=
  inferInstanceAs (NormedAddCommGroup (Space →L[ℝ] ℝ))

noncomputable instance : NormedSpace ℝ TestDual :=
  inferInstanceAs (NormedSpace ℝ (Space →L[ℝ] ℝ))

lemma image_bound (f : ellInftyOmega1) : ‖image f‖ ≤ ‖f‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro g
  exact (pair_bound f g).trans_eq (mul_comm _ _)

noncomputable def embed : ellInftyOmega1 →L[ℝ] StrongDual ℝ (StrongDual ℝ Space) :=
  LinearMap.mkContinuous
    { toFun := image
      map_add' := fun f h => by
        ext g
        change pairVal (f+h) g = pairVal f g + pairVal h g
        apply Filter.Tendsto.limUnder_eq
        simpa only [approx_add, map_add] using (pair_lim f g).add (pair_lim h g)
      map_smul' := fun r f => by
        ext g
        change pairVal (r • f) g = r • pairVal f g
        apply Filter.Tendsto.limUnder_eq
        simpa only [approx_smul, map_smul] using (pair_lim f g).const_smul r }
    1 (fun f => by simpa using image_bound f)

lemma recovers (f : ellInftyOmega1) (i : Omega1) :
    embed f (ContinuousMap.evalCLM ℝ (code i)) = f i := by
  change limUnder (fine : Filter _) (fun s => approx f s (code i)) = f i
  apply Filter.Tendsto.limUnder_eq
  apply tendsto_const_nhds.congr'
  have h : ∀ᶠ s : Finset Omega1 in (fine : Filter _), i ∈ s :=
    (Ultrafilter.of_le atTop) (Filter.eventually_finset_mem_atTop i)
  filter_upwards [h] with s hs
  simp [approx, pick_code s i hs]

lemma embed_lower (f : ellInftyOmega1) : ‖f‖ ≤ ‖embed f‖ := by
  apply lp.norm_le_of_forall_le (norm_nonneg _)
  intro i
  let ev : StrongDual ℝ Space := ContinuousMap.evalCLM ℝ (code i)
  have hev : ‖ev‖ ≤ 1 := by
    apply ev.opNorm_le_bound zero_le_one
    intro g
    simpa [ev] using g.norm_coe_le_norm (code i)
  calc
    ‖f i‖ = ‖embed f ev‖ := congrArg norm (recovers f i).symm
    _ ≤ ‖embed f‖ * ‖ev‖ := (embed f).le_opNorm _
    _ ≤ ‖embed f‖ := by simpa using mul_le_mul_of_nonneg_left hev (norm_nonneg (embed f))

end OMA.Aux117527

open OMA.Aux117527
theorem OMA.solution : type_of% @OMA.S_mo_117527.main := by
  refine ⟨Space, inferInstance, inferInstance, inferInstance, sep_sat Space, Or.inl ?_⟩
  exact ⟨embed, 1, zero_lt_one, fun f => by simpa using embed_lower f⟩

