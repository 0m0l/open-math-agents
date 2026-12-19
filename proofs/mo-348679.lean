import OMAStatements.S_mo_348679

/-!
# Proof for MO-348679: Projective vs. algebraic tensor products over Fréchet algebras

We prove the main bijectivity theorem: for any unital Fréchet `ℂ`-algebra `A`, any
finitely generated projective non-degenerate right Fréchet `A`-module `M`, and
any non-degenerate left Fréchet `A`-module `N`, the canonical `ℂ`-linear map
`canonTensorMap A M N : M ⊗_A N →ₗ[ℂ] M \hat{⊗}_A N` is bijective.

Main steps:
1. Establish `PolynormableSpace ℂ` and `BaireSpace` for Fréchet `ℂ`-spaces.
2. Prove the Banach open mapping theorem for surjective continuous `ℂ`-linear
   maps between Fréchet spaces (`frechet_isOpenMap_of_surjective`).
3. Deduce that any algebraic right `A`-linear splitting `M → A^k` of a finite
   spanning surjection `A^k → M` is automatically continuous, yielding continuous
   dual basis maps `φ i : M →L[ℂ] A`.
4. Lift `(m, n) ↦ (φ i m • n)_i` continuously to `M \hat{⊗}_A N →L[ℂ] (Fin k → N)`,
   construct the explicit inverse `M \hat{⊗}_A N →ₗ[ℂ] M ⊗_A N`, and show both
   compositions equal the identity using density of `M ⊗_ℂ N` and Hausdorffness
   of `M \hat{⊗}_A N`.
-/

namespace OMA.S_mo_348679

open scoped TensorProduct Topology Uniformity Pointwise ComplexOrder
open Filter Set NNReal

section FrechetInfrastructure

private lemma locallyConvexSpace_complex_of_real (E : Type*)
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [LocallyConvexSpace ℝ E] :
    LocallyConvexSpace ℂ E := by
  refine ⟨fun x => (LocallyConvexSpace.convex_basis (𝕜 := ℝ) x).to_hasBasis ?_ ?_⟩
  · intro s ⟨hs_nhds, hs_conv⟩
    refine ⟨s, ⟨hs_nhds, ?_⟩, Subset.rfl⟩
    intro a ha b hb u v hu hv huv
    obtain ⟨ru, hru, rfl⟩ := RCLike.nonneg_iff_exists_ofReal.mp hu
    obtain ⟨rv, hrv, rfl⟩ := RCLike.nonneg_iff_exists_ofReal.mp hv
    have huv' : ru + rv = 1 := by
      exact Complex.ofReal_injective (by simpa using huv)
    simpa [RCLike.ofReal_real_eq_id, Complex.real_smul] using hs_conv ha hb hru hrv huv'
  · intro s ⟨hs_nhds, hs_conv⟩
    refine ⟨s, ⟨hs_nhds, ?_⟩, Subset.rfl⟩
    intro a ha b hb u v hu hv huv
    have hcu : (0 : ℂ) ≤ (u : ℂ) := RCLike.ofReal_nonneg.mpr hu
    have hcv : (0 : ℂ) ≤ (v : ℂ) := RCLike.ofReal_nonneg.mpr hv
    have hcuv : (u : ℂ) + (v : ℂ) = 1 := by exact_mod_cast huv
    simpa [Complex.real_smul] using hs_conv ha hb hcu hcv hcuv

private lemma polynormableSpace_complex (E : Type*)
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E] :
    PolynormableSpace ℂ E := by
  have : ContinuousSMul ℝ E :=
    ⟨(continuous_smul (M := ℂ) (X := E)).comp
      ((Complex.continuous_ofReal.comp continuous_fst).prodMk continuous_snd)⟩
  have : LocallyConvexSpace ℂ E := locallyConvexSpace_complex_of_real E
  exact LocallyConvexSpace.toPolynormableSpace

private lemma uniformSpace_isCountablyGenerated_of_firstCountable (E : Type*)
    [AddCommGroup E] [UniformSpace E] [IsUniformAddGroup E] [FirstCountableTopology E] :
    (𝓤 E).IsCountablyGenerated := by
  rw [_root_.uniformity_eq_comap_nhds_zero E]
  have : (𝓝 (0 : E)).IsCountablyGenerated := inferInstance
  exact inferInstance

private lemma baireSpace_of_frechet (E : Type*)
    [AddCommGroup E] [UniformSpace E] [IsUniformAddGroup E]
    [FirstCountableTopology E] [CompleteSpace E] :
    BaireSpace E := by
  have : (𝓤 E).IsCountablyGenerated := uniformSpace_isCountablyGenerated_of_firstCountable E
  have : TopologicalSpace.IsCompletelyPseudoMetrizableSpace E :=
    TopologicalSpace.IsCompletelyPseudoMetrizableSpace.of_completeSpace_pseudometrizable
  exact BaireSpace.of_completelyPseudoMetrizable

private lemma frechet_isOpenMap_of_surjective {E F : Type*}
    [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℂ E]
    [LocallyConvexSpace ℝ E] [FirstCountableTopology E] [CompleteSpace E]
    [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F] [ContinuousSMul ℂ F]
    [LocallyConvexSpace ℝ F] [FirstCountableTopology F] [CompleteSpace F] [T2Space F]
    (f : E →L[ℂ] F) (hf : Function.Surjective f) :
    IsOpenMap f := by
  have : ContinuousSMul ℝ E :=
    ⟨(continuous_smul (M := ℂ) (X := E)).comp
      ((Complex.continuous_ofReal.comp continuous_fst).prodMk continuous_snd)⟩
  have : ContinuousSMul ℝ F :=
    ⟨(continuous_smul (M := ℂ) (X := F)).comp
      ((Complex.continuous_ofReal.comp continuous_fst).prodMk continuous_snd)⟩
  obtain ⟨x, hx_basis, hx_prop⟩ := exists_nhds_hasAntitoneBasis_absConvex_open_add_closure_subset ℝ E
  obtain ⟨y, hy_basis, _⟩ := exists_nhds_hasAntitoneBasis_absConvex_open_add_closure_subset ℝ F
  have hx_open : ∀ n, IsOpen (x n) := fun n => (hx_prop n).1
  have hx_abs : ∀ n, AbsConvex ℝ (x n) := fun n => (hx_prop n).2.1
  have hx_add : ∀ n, x (n + 1) + x (n + 1) ⊆ x n := fun n => (hx_prop n).2.2.1
  have hx_closure : ∀ n, closure (x (n + 1)) ⊆ x n := fun n => (hx_prop n).2.2.2
  have hx_zero : ∀ n, (0 : E) ∈ x n := fun n => mem_of_mem_nhds (hx_basis.mem_of_mem trivial)
  have hx_symm : ∀ n {e : E}, e ∈ x n → -e ∈ x n := fun n {e} he => by
    have hbal := (hx_abs n).1 (-1 : ℝ) (by norm_num)
    simpa [neg_one_smul] using hbal (Set.smul_mem_smul_set he)
  have : BaireSpace F := baireSpace_of_frechet F
  have hclosure_nhds : ∀ n : ℕ, closure (f '' x n) ∈ 𝓝 (0 : F) := by
    intro n
    have hcovE : (⋃ k : ℕ, (k : ℝ) • x (n + 1)) = Set.univ := by
      rw [Set.eq_univ_iff_forall]
      intro e
      have habs : Absorbent ℝ (x (n + 1)) :=
        absorbent_nhds_zero ((hx_open (n + 1)).mem_nhds (hx_zero (n + 1)))
      have hev := (absorbent_iff_eventually_nhdsNE_zero.mp habs) e
      have htend : Tendsto (fun k : ℕ => (k : ℝ)⁻¹) atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
          (Filter.eventually_atTop.mpr
            ⟨1, fun k hk => inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))⟩)
      obtain ⟨k, hmem, hk1⟩ := ((htend.eventually hev).and (Filter.eventually_ge_atTop 1)).exists
      exact Set.mem_iUnion.mpr
        ⟨k, (k : ℝ)⁻¹ • e, hmem, smul_inv_smul₀ (Nat.cast_ne_zero.mpr (by omega)) e⟩
    have hcovF : (⋃ k : ℕ, closure (f '' ((k : ℝ) • x (n + 1)))) = Set.univ := by
      rw [Set.eq_univ_iff_forall]
      intro w
      obtain ⟨e, rfl⟩ := hf w
      have he : e ∈ ⋃ k : ℕ, (k : ℝ) • x (n + 1) := by rw [hcovE]; trivial
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp he
      exact Set.mem_iUnion.mpr ⟨k, subset_closure ⟨e, hk, rfl⟩⟩
    obtain ⟨k, z, hz⟩ := nonempty_interior_of_iUnion_of_closed (fun _ => isClosed_closure) hcovF
    by_cases hk0 : k = 0
    · subst hk0
      have hsub0 : closure (f '' ((0 : ℝ) • x (n + 1))) ⊆ ({0} : Set F) := by
        refine closure_minimal ?_ isClosed_singleton
        rintro _ ⟨e, ⟨a, ha, rfl⟩, rfl⟩
        simp only [zero_smul, map_zero, Set.mem_singleton_iff]
      have hz' : z ∈ interior (closure (f '' ((0 : ℝ) • x (n + 1)))) := by
        simpa using hz
      have hz0 : ({0} : Set F) ∈ 𝓝 z :=
        Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp hz') hsub0
      have hz_eq : z = 0 := by simpa using mem_of_mem_nhds hz0
      rw [hz_eq] at hz0
      refine Filter.mem_of_superset hz0 ?_
      rintro w rfl
      exact subset_closure ⟨0, hx_zero n, f.map_zero⟩
    · have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
      have hsmul_img : f '' ((k : ℝ) • x (n + 1)) = (k : ℝ) • (f '' x (n + 1)) := by
        ext w
        constructor
        · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
          exact ⟨f e, ⟨e, he, rfl⟩, (f.map_smul (k : ℂ) e).symm⟩
        · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
          exact ⟨(k : ℝ) • e, Set.smul_mem_smul_set he, f.map_smul (k : ℂ) e⟩
      have hint_ne : (interior (closure (f '' x (n + 1)))).Nonempty := by
        refine ⟨(k : ℝ)⁻¹ • z, ?_⟩
        have hopen : IsOpen ((fun w : F => (k : ℝ) • w) ⁻¹'
            interior (closure (f '' ((k : ℝ) • x (n + 1))))) :=
          isOpen_interior.preimage (continuous_const_smul (k : ℝ))
        have hsub : (fun w : F => (k : ℝ) • w) ⁻¹' closure (f '' ((k : ℝ) • x (n + 1))) ⊆
            closure (f '' x (n + 1)) := by
          rw [hsmul_img]
          intro w hw
          have hcl : (fun u : F => (k : ℝ)⁻¹ • u) '' closure ((k : ℝ) • (f '' x (n + 1))) ⊆
              closure ((fun u : F => (k : ℝ)⁻¹ • u) '' ((k : ℝ) • (f '' x (n + 1)))) :=
            image_closure_subset_closure_image (continuous_const_smul (k : ℝ)⁻¹)
          have himg : (fun u : F => (k : ℝ)⁻¹ • u) '' ((k : ℝ) • (f '' x (n + 1))) ⊆
              f '' x (n + 1) := by
            rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
            simpa [inv_smul_smul₀ hk_ne] using hu
          refine (closure_mono himg) (hcl ⟨(k : ℝ) • w, hw, ?_⟩)
          exact inv_smul_smul₀ hk_ne w
        refine interior_maximal (Subset.trans (Set.preimage_mono interior_subset) hsub) hopen ?_
        simpa [Set.mem_preimage, smul_inv_smul₀ hk_ne] using hz
      obtain ⟨w, hw⟩ := hint_ne
      let U : Set F := (fun v => w - v) ⁻¹' interior (closure (f '' x (n + 1)))
      have hU_open : IsOpen U := isOpen_interior.preimage (continuous_const.sub continuous_id)
      have hU_zero : (0 : F) ∈ U := by simpa [U] using hw
      refine Filter.mem_of_superset (hU_open.mem_nhds hU_zero) ?_
      intro v hv
      have h1 : w ∈ closure (f '' x (n + 1)) := interior_subset hw
      have h2 : w - v ∈ closure (f '' x (n + 1)) := interior_subset hv
      have hv_eq : v = w - (w - v) := by abel
      rw [hv_eq]
      have hsub_cl : closure (f '' x (n + 1)) - closure (f '' x (n + 1)) ⊆
          closure (f '' x (n + 1) - f '' x (n + 1)) := by
        rintro _ ⟨a, ha, b, hb, rfl⟩
        exact map_mem_closure₂ continuous_sub ha hb fun _ hpa _ hpb => Set.sub_mem_sub hpa hpb
      have hsub_im : f '' x (n + 1) - f '' x (n + 1) ⊆ f '' x n := by
        rintro _ ⟨_, ⟨e₁, he₁, rfl⟩, _, ⟨e₂, he₂, rfl⟩, rfl⟩
        exact ⟨e₁ + (-e₂), hx_add n (Set.add_mem_add he₁ (hx_symm (n + 1) he₂)),
          by simp [sub_eq_add_neg]⟩
      exact (closure_mono hsub_im) (hsub_cl (Set.sub_mem_sub h1 h2))
  have happrox : ∀ N : ℕ, closure (f '' x (N + 2)) ⊆ f '' x N := by
    intro N w hw
    have hstep_exists : ∀ (k : ℕ) (z : F), z ∈ closure (f '' x (N + 2 + k)) →
        ∃ e ∈ x (N + 2 + k), z - f e ∈ closure (f '' x (N + 3 + k)) ∧ z - f e ∈ y k := by
      intro k z hz
      let W : Set F := interior (closure (f '' x (N + 3 + k))) ∩ y k
      have hW_nhds : W ∈ 𝓝 (0 : F) :=
        Filter.inter_mem (interior_mem_nhds.mpr (hclosure_nhds (N + 3 + k)))
          (hy_basis.mem_of_mem trivial)
      have hpre_nhds : (fun v => z - v) ⁻¹' W ∈ 𝓝 z := by
        have hcont : ContinuousAt (fun v => z - v) z :=
          (continuous_const.sub continuous_id).continuousAt
        rw [ContinuousAt, sub_self] at hcont
        exact hcont hW_nhds
      obtain ⟨v, hvW, e, he, rfl⟩ := (mem_closure_iff_nhds.mp hz) _ hpre_nhds
      exact ⟨e, he, interior_subset hvW.1, hvW.2⟩
    choose next_e next_he next_hcl next_hy using hstep_exists
    let step : ∀ k : ℕ, { z : F // z ∈ closure (f '' x (N + 2 + k)) } :=
      Nat.rec ⟨w, hw⟩ fun k p =>
        ⟨p.1 - f (next_e k p.1 p.2), by
          simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using next_hcl k p.1 p.2⟩
    let z : ℕ → F := fun k => (step k).1
    let e : ℕ → E := fun k => next_e k (step k).1 (step k).2
    have he_mem : ∀ k, e k ∈ x (N + 2 + k) := fun k => next_he k (step k).1 (step k).2
    have hz_succ : ∀ k, z (k + 1) = z k - f (e k) := fun _ => rfl
    have hz_y : ∀ k, z (k + 1) ∈ y k := fun k => next_hy k (step k).1 (step k).2
    have hsum_range : ∀ d m : ℕ, (∑ i ∈ Finset.range d, e (m + i)) ∈ x (N + 1 + m) := by
      intro d
      induction d with
      | zero =>
        intro m
        simpa using hx_zero (N + 1 + m)
      | succ d ih =>
        intro m
        rw [Finset.sum_range_succ']
        have h1 : (∑ i ∈ Finset.range d, e ((m + 1) + i)) ∈ x (N + 1 + (m + 1)) := ih (m + 1)
        have h2 : e (m + 0) ∈ x (N + 2 + m) := he_mem m
        have hsum_add : (∑ i ∈ Finset.range d, e (m + 1 + i)) + e m ∈
            x (N + 2 + m) + x (N + 2 + m) := by
          refine Set.add_mem_add ?_ h2
          simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h1
        have hmem := hx_add (N + 1 + m)
        have heq_idx : N + 1 + m + 1 = N + 2 + m := by omega
        rw [heq_idx] at hmem
        refine hmem ?_
        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hsum_add
    let s : ℕ → E := fun K => ∑ i ∈ Finset.range K, e i
    have hs_cauchy : CauchySeq s := by
      rw [cauchySeq_iff]
      intro U hU
      rw [uniformity_eq_comap_nhds_zero E, Filter.mem_comap] at hU
      rcases hU with ⟨V, hV, hVU⟩
      obtain ⟨M, hMV⟩ := hx_basis.mem_iff.mp hV
      refine ⟨M, fun m hm n hn => hVU ?_⟩
      rcases le_total m n with hmn | hnm
      · have hdiff : s n - s m = ∑ i ∈ Finset.range (n - m), e (m + i) := by
          have hadd : m + (n - m) = n := Nat.add_sub_of_le hmn
          have h := Finset.sum_range_add e m (n - m)
          rw [hadd] at h
          exact sub_eq_of_eq_add' h
        change s n - s m ∈ V
        rw [hdiff]
        have hx1 : (∑ i ∈ Finset.range (n - m), e (m + i)) ∈ x (N + 1 + m) :=
          hsum_range (n - m) m
        have hle : M ≤ N + 1 + m := by omega
        exact hMV (hx_basis.antitone hle hx1)
      · have hdiff : s m - s n = ∑ i ∈ Finset.range (m - n), e (n + i) := by
          have hadd : n + (m - n) = m := Nat.add_sub_of_le hnm
          have h := Finset.sum_range_add e n (m - n)
          rw [hadd] at h
          exact sub_eq_of_eq_add' h
        change s n - s m ∈ V
        rw [show s n - s m = -(s m - s n) by abel, hdiff]
        have hx1 : (∑ i ∈ Finset.range (m - n), e (n + i)) ∈ x (N + 1 + n) :=
          hsum_range (m - n) n
        have hle : M ≤ N + 1 + n := by omega
        exact hMV (hx_symm M (hx_basis.antitone hle hx1))
    obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hs_cauchy
    have hu_mem : u ∈ x N := by
      have hs_mem : ∀ K, s K ∈ x (N + 1) := fun K => by simpa [s] using hsum_range K 0
      exact hx_closure N (mem_closure_of_tendsto hu (Eventually.of_forall hs_mem))
    have hfs : ∀ K : ℕ, f (s K) = w - z K := by
      intro K
      induction K with
      | zero => simp [s, z, step, sub_self]
      | succ K ih =>
        rw [show s (K + 1) = s K + e K from Finset.sum_range_succ e K, f.map_add, ih, hz_succ K]
        abel
    have hz_tendsto : Tendsto z atTop (𝓝 (0 : F)) := by
      rw [hy_basis.tendsto_right_iff]
      intro m _
      rw [eventually_atTop]
      refine ⟨m + 1, fun k hk => ?_⟩
      obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hk
      have hk1 : m + 1 + k' = (m + k') + 1 := by omega
      rw [hk1]
      exact hy_basis.antitone (by omega) (hz_y (m + k'))
    have hfs_tendsto_w : Tendsto (fun K => f (s K)) atTop (𝓝 w) := by
      have hw_sub : Tendsto (fun K => w - z K) atTop (𝓝 (w - 0)) :=
        tendsto_const_nhds.sub hz_tendsto
      rw [sub_zero] at hw_sub
      simpa [hfs] using hw_sub
    have hfs_tendsto_fu : Tendsto (fun K => f (s K)) atTop (𝓝 (f u)) :=
      (f.continuous.tendsto u).comp hu
    have hfu_eq : f u = w := tendsto_nhds_unique hfs_tendsto_fu hfs_tendsto_w
    exact ⟨u, hu_mem, hfu_eq⟩
  rw [isOpenMap_iff_nhds_le]
  intro e U hU
  rw [← map_add_left_nhds_zero e] at hU
  have hV : (fun x => e + x) ⁻¹' (f ⁻¹' U) ∈ 𝓝 0 := Filter.mem_map.mp hU
  obtain ⟨N, hNV⟩ := hx_basis.mem_iff.mp hV
  have himg_nhds : f '' x N ∈ 𝓝 (0 : F) :=
    Filter.mem_of_superset (hclosure_nhds (N + 2)) (happrox N)
  rw [← map_add_left_nhds_zero (f e)]
  refine Filter.mem_map.mpr (Filter.mem_of_superset himg_nhds ?_)
  rintro v ⟨e', he', rfl⟩
  have hmem : e' ∈ (fun x => e + x) ⁻¹' (f ⁻¹' U) :=
    hNV (hx_basis.antitone (by omega) he')
  change f (e + e') ∈ U at hmem
  simpa [map_add] using hmem

end FrechetInfrastructure

section ContinuousDualBasis

private lemma exists_continuous_dual_basis
    (A M : Type*)
    [Ring A] [Algebra ℂ A]
    [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [ContinuousSMul ℂ A]
    [LocallyConvexSpace ℝ A] [FirstCountableTopology A] [CompleteSpace A] [T2Space A]
    [AddCommGroup M] [Module ℂ M] [Module Aᵐᵒᵖ M] [IsScalarTower ℂ Aᵐᵒᵖ M]
    [UniformSpace M] [IsUniformAddGroup M] [ContinuousSMul ℂ M]
    [LocallyConvexSpace ℝ M] [FirstCountableTopology M] [CompleteSpace M] [T2Space M]
    [ContinuousSMul Aᵐᵒᵖ M]
    [Module.Finite Aᵐᵒᵖ M] [Module.Projective Aᵐᵒᵖ M] :
    ∃ (k : ℕ) (m : Fin k → M) (φ : Fin k → M →L[ℂ] A),
      (∀ i (a : A) (x : M), φ i (MulOpposite.op a • x) = φ i x * a) ∧
      (∀ x : M, (∑ i, MulOpposite.op (φ i x) • m i) = x) := by
  obtain ⟨k, m, hm_span⟩ := Module.Finite.exists_fin (R := Aᵐᵒᵖ) (M := M)
  let π : (Fin k → Aᵐᵒᵖ) →ₗ[Aᵐᵒᵖ] M :=
    { toFun := fun a => ∑ i, a i • m i
      map_add' := fun a b => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r a => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  have hπ_surj : Function.Surjective π := by
    intro v
    have hv : v ∈ Submodule.span Aᵐᵒᵖ (Set.range m) := hm_span ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hv
    refine ⟨fun i => c i, ?_⟩
    simpa [π, Finsupp.sum_fintype] using hc
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property π LinearMap.id hπ_surj
  have hπσ : ∀ x : M, π (σ x) = x := fun x => LinearMap.congr_fun hσ x
  let πA : (Fin k → A) →L[ℂ] M :=
    { toFun := fun a => ∑ i, MulOpposite.op (a i) • m i
      map_add' := fun a b => by
        simp only [Pi.add_apply, MulOpposite.op_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c a => by
        simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hop : MulOpposite.op (c • a i) = c • MulOpposite.op (a i) := by
          rw [Algebra.smul_def, Algebra.smul_def, MulOpposite.op_mul]
          change MulOpposite.op (a i) * algebraMap ℂ Aᵐᵒᵖ c =
            algebraMap ℂ Aᵐᵒᵖ c * MulOpposite.op (a i)
          exact (Algebra.commutes c (MulOpposite.op (a i))).symm
        rw [hop, smul_assoc]
      cont := continuous_finsetSum _ fun i _ =>
        (MulOpposite.continuous_op.comp (continuous_apply i)).smul continuous_const }
  have hπA_surj : Function.Surjective πA := fun x =>
    ⟨fun i => MulOpposite.unop (σ x i), by simpa [πA, π] using hπσ x⟩
  have hπA_open : IsOpenMap πA := frechet_isOpenMap_of_surjective πA hπA_surj
  let PA : (Fin k → A) →L[ℂ] (Fin k → A) :=
    { toFun := fun a i => ∑ j, MulOpposite.unop (σ (m j) i) * a j
      map_add' := fun a b => by
        ext i
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c a => by
        ext i
        simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Algebra.smul_def, Algebra.smul_def, Algebra.commutes, ← mul_assoc,
          ← Algebra.commutes]
      cont := continuous_pi fun i =>
        continuous_finsetSum _ fun j _ =>
          continuous_const.mul (continuous_apply j) }
  have hPA_eq : ∀ a : Fin k → A, PA a = fun i => MulOpposite.unop (σ (πA a) i) := by
    intro a
    ext i
    have hσπ : σ (πA a) = ∑ j, MulOpposite.op (a j) • σ (m j) := by
      change σ (∑ j, MulOpposite.op (a j) • m j) = _
      simp only [map_sum, LinearMap.map_smul]
    have hunop_sum : ∀ (s : Finset (Fin k)) (g : Fin k → Aᵐᵒᵖ),
        MulOpposite.unop (∑ j ∈ s, g j) = ∑ j ∈ s, MulOpposite.unop (g j) := by
      intro s g
      induction s using Finset.cons_induction with
      | empty => simp
      | cons j s hj ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        simp [ih]
    rw [hσπ]
    simp only [PA, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hunop_sum Finset.univ fun j => MulOpposite.op (a j) * σ (m j) i]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MulOpposite.unop_mul, MulOpposite.unop_op]
  have hσA_cont : Continuous (fun x : M => fun i => MulOpposite.unop (σ x i)) := by
    rw [continuous_def]
    intro U hU
    have hpre : (fun x : M => fun i => MulOpposite.unop (σ x i)) ⁻¹' U = πA '' (PA ⁻¹' U) := by
      ext x
      constructor
      · intro hx
        obtain ⟨a, ha⟩ := hπA_surj x
        refine ⟨a, ?_, ha⟩
        rw [Set.mem_preimage, hPA_eq a, ha]
        exact hx
      · rintro ⟨a, ha, rfl⟩
        simpa [hPA_eq a] using ha
    rw [hpre]
    exact hπA_open _ (hU.preimage PA.continuous)
  let φ : Fin k → M →L[ℂ] A := fun i =>
    { toFun := fun x => MulOpposite.unop (σ x i)
      map_add' := fun x y => by simp only [map_add, Pi.add_apply, MulOpposite.unop_add]
      map_smul' := fun c x => by
        have hcx : σ (c • x) = c • σ x := by
          have hc1 : c • x = (algebraMap ℂ Aᵐᵒᵖ c) • x := (algebraMap_smul Aᵐᵒᵖ c x).symm
          rw [hc1, LinearMap.map_smul, algebraMap_smul]
        rw [hcx, Pi.smul_apply, MulOpposite.unop_smul]
        rfl
      cont := (continuous_apply i).comp hσA_cont }
  refine ⟨k, m, φ, ?_, ?_⟩
  · intro i a x
    simp only [φ, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
    rw [LinearMap.map_smul, Pi.smul_apply, smul_eq_mul, MulOpposite.unop_mul, MulOpposite.unop_op]
  · intro x
    simpa [φ, π] using hπσ x

end ContinuousDualBasis

section BilinearBounds

private lemma projTensorSeminormRep_nonempty {M N : Type*}
    [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (p : Seminorm ℂ M) (q : Seminorm ℂ N) (z : M ⊗[ℂ] N) :
    (projTensorSeminormRep p q z).Nonempty := by
  induction z using TensorProduct.induction_on with
  | zero =>
    exact ⟨0, 0, Fin.elim0, Fin.elim0, by simp, by simp⟩
  | tmul m n =>
    exact ⟨p m * q n, 1, fun _ => m, fun _ => n, by simp, by simp⟩
  | add z₁ z₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨c₁, r₁, x₁, y₁, hz₁, hc₁⟩
    rcases ih₂ with ⟨c₂, r₂, x₂, y₂, hz₂, hc₂⟩
    refine ⟨c₁ + c₂, r₁ + r₂, Fin.append x₁ x₂, Fin.append y₁ y₂, ?_, ?_⟩
    · rw [hz₁, hz₂, Fin.sum_univ_add]
      congr 1 <;> refine Finset.sum_congr rfl fun i _ => by simp
    · rw [hc₁, hc₂, Fin.sum_univ_add]
      congr 1 <;> refine Finset.sum_congr rfl fun i _ => by simp

private lemma projTensorSeminormRep_bddBelow {M N : Type*}
    [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (p : Seminorm ℂ M) (q : Seminorm ℂ N) (z : M ⊗[ℂ] N) :
    BddBelow (projTensorSeminormRep p q z) := by
  refine ⟨0, ?_⟩
  rintro c ⟨r, x, y, -, rfl⟩
  exact Finset.sum_nonneg fun i _ => mul_nonneg (apply_nonneg p (x i)) (apply_nonneg q (y i))

private lemma projTensorPre_withSeminorms (M N : Type*)
    [AddCommGroup M] [Module ℂ M] [TopologicalSpace M]
    [AddCommGroup N] [Module ℂ N] [TopologicalSpace N] :
    WithSeminorms (projTensorSeminormFamily M N) :=
  (SeminormFamily.withSeminorms_iff_uniformSpace_eq_iInf _).mpr rfl

private lemma projTensorSeminorm_tmul_le {M N : Type*}
    [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (p : Seminorm ℂ M) (q : Seminorm ℂ N) (m : M) (n : N) :
    projTensorSeminorm p q (m ⊗ₜ[ℂ] n) ≤ p m * q n :=
  csInf_le (projTensorSeminormRep_bddBelow p q (m ⊗ₜ[ℂ] n))
    ⟨1, fun _ => m, fun _ => n, by simp, by simp⟩

private lemma projTensorSeminorm_lift_le {M N E : Type*}
    [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    [AddCommGroup E] [Module ℂ E]
    (p : Seminorm ℂ M) (q : Seminorm ℂ N) (r : Seminorm ℂ E)
    (B : M →ₗ[ℂ] N →ₗ[ℂ] E)
    (hB : ∀ m n, r (B m n) ≤ p m * q n) (z : M ⊗[ℂ] N) :
    r (TensorProduct.lift B z) ≤ projTensorSeminorm p q z := by
  refine le_csInf (projTensorSeminormRep_nonempty p q z) ?_
  rintro c ⟨k, x, y, rfl, rfl⟩
  rw [map_sum]
  have hsum_le : ∀ (s : Finset (Fin k)) (g : Fin k → E),
      r (∑ i ∈ s, g i) ≤ ∑ i ∈ s, r (g i) := by
    intro s g
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s hi ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      exact le_trans (map_add_le_add r _ _) (add_le_add le_rfl ih)
  refine le_trans (hsum_le Finset.univ _) ?_
  refine Finset.sum_le_sum fun i _ => ?_
  simpa using hB (x i) (y i)

private lemma continuous_bilinear_seminorm_bound {E F G : Type*}
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℂ F] [LocallyConvexSpace ℝ F]
    [AddCommGroup G] [Module ℂ G] [TopologicalSpace G]
    (B : E →ₗ[ℂ] F →ₗ[ℂ] G)
    (hcont : Continuous (fun p : E × F => B p.1 p.2))
    (r : Seminorm ℂ G) (hr : Continuous r) :
    ∃ (p : Seminorm ℂ E) (_ : Continuous p) (q : Seminorm ℂ F) (_ : Continuous q),
      ∀ e f, r (B e f) ≤ p e * q f := by
  have : PolynormableSpace ℂ E := polynormableSpace_complex E
  have : PolynormableSpace ℂ F := polynormableSpace_complex F
  have hpE := PolynormableSpace.withSeminorms ℂ E
  have hpF := PolynormableSpace.withSeminorms ℂ F
  have hpre : (fun p : E × F => r (B p.1 p.2)) ⁻¹' Set.Iio 1 ∈ 𝓝 ((0 : E), (0 : F)) := by
    have h0 : (fun p : E × F => r (B p.1 p.2)) (0, 0) < 1 := by simp
    exact (isOpen_Iio.preimage (hr.comp hcont)).mem_nhds h0
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre
  rcases hpre with ⟨U, hU, V, hV, hUV⟩
  obtain ⟨⟨sE, ε⟩, hε, hsEU⟩ := hpE.hasBasis_zero_ball.mem_iff.mp hU
  obtain ⟨⟨sF, δ⟩, hδ, hsFV⟩ := hpF.hasBasis_zero_ball.mem_iff.mp hV
  dsimp only at hε hsEU hδ hsFV
  let p₀ : Seminorm ℂ E := sE.sup fun p => p.1
  let q₀ : Seminorm ℂ F := sF.sup fun q => q.1
  have hp₀ : Continuous p₀ := Seminorm.continuous_finsetSup fun p _ => p.2
  have hq₀ : Continuous q₀ := Seminorm.continuous_finsetSup fun q _ => q.2
  let cε : ℝ≥0 := ⟨ε⁻¹, inv_nonneg.mpr hε.le⟩
  let cδ : ℝ≥0 := ⟨δ⁻¹, inv_nonneg.mpr hδ.le⟩
  let p : Seminorm ℂ E := cε • p₀
  let q : Seminorm ℂ F := cδ • q₀
  have hp : Continuous p := hp₀.const_smul (cε : ℝ)
  have hq : Continuous q := hq₀.const_smul (cδ : ℝ)
  refine ⟨p, hp, q, hq, fun e f => ?_⟩
  have hball : ∀ {e' : E} {f' : F}, p e' < 1 → q f' < 1 → r (B e' f') < 1 := by
    intro e' f' he' hf'
    have he0 : e' ∈ p₀.ball 0 ε := by
      rw [Seminorm.mem_ball_zero]
      have he1 : ε⁻¹ * p₀ e' < 1 := he'
      simpa [mul_one] using (inv_mul_lt_iff₀ hε).mp he1
    have hf0 : f' ∈ q₀.ball 0 δ := by
      rw [Seminorm.mem_ball_zero]
      have hf1 : δ⁻¹ * q₀ f' < 1 := hf'
      simpa [mul_one] using (inv_mul_lt_iff₀ hδ).mp hf1
    exact hUV (Set.mk_mem_prod (hsEU he0) (hsFV hf0))
  refine le_of_forall_pos_lt_add fun t ht => ?_
  let t' : ℝ := min 1 (t / (p e + q f + 2))
  have ht'_pos : 0 < t' := by
    refine lt_min zero_lt_one (div_pos ht ?_)
    linarith [apply_nonneg p e, apply_nonneg q f]
  have ht'_le_one : t' ≤ 1 := min_le_left _ _
  have ht'_le_div : t' ≤ t / (p e + q f + 2) := min_le_right _ _
  let a : ℝ := p e + t'
  let b : ℝ := q f + t'
  have ha : 0 < a := add_pos_of_nonneg_of_pos (apply_nonneg p e) ht'_pos
  have hb : 0 < b := add_pos_of_nonneg_of_pos (apply_nonneg q f) ht'_pos
  have ha1 : p ((a⁻¹ : ℂ) • e) < 1 := by
    rw [map_smul_eq_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le,
      inv_mul_lt_iff₀ ha, mul_one]
    linarith
  have hb1 : q ((b⁻¹ : ℂ) • f) < 1 := by
    rw [map_smul_eq_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hb.le,
      inv_mul_lt_iff₀ hb, mul_one]
    linarith
  have hlt := hball ha1 hb1
  simp only [map_smul, LinearMap.smul_apply, map_smul_eq_mul,
    norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le,
    Real.norm_of_nonneg hb.le] at hlt
  have hle : r (B e f) < a * b := by
    have hab : 0 < a * b := mul_pos ha hb
    calc
      r (B e f) = (a * b) * (b⁻¹ * (a⁻¹ * r (B e f))) := by
        field_simp [ha.ne', hb.ne']
      _ < (a * b) * 1 := mul_lt_mul_of_pos_left hlt hab
      _ = a * b := mul_one _
  have hden_pos : 0 < p e + q f + 2 := by linarith [apply_nonneg p e, apply_nonneg q f]
  have hmul_lt : (p e + q f + t') * t' ≤ (p e + q f + 2) * t' := by
    gcongr
    linarith
  have hmul_le_t : (p e + q f + 2) * t' ≤ t := by
    calc
      (p e + q f + 2) * t' ≤ (p e + q f + 2) * (t / (p e + q f + 2)) := by
        gcongr
      _ = t := mul_div_cancel₀ t hden_pos.ne'
  have hbound : a * b = p e * q f + (p e + q f + t') * t' := by
    dsimp [a, b]
    ring
  linarith

end BilinearBounds

section MainTheorem

private lemma projModTensor_t2Space
    (A M N : Type*) [Ring A] [Algebra ℂ A]
    [AddCommGroup M] [Module ℂ M] [Module Aᵐᵒᵖ M] [IsScalarTower ℂ Aᵐᵒᵖ M]
    [TopologicalSpace M]
    [AddCommGroup N] [Module ℂ N] [Module A N] [IsScalarTower ℂ A N]
    [TopologicalSpace N] :
    T2Space (ProjModTensor A M N) := by
  have : IsClosed (closedBalancedSubmodule A M N : Set (ProjTensorProd M N)) :=
    Submodule.isClosed_topologicalClosure _
  have : T3Space (ProjModTensor A M N) := Submodule.t3_quotient_of_isClosed _
  exact inferInstance

private lemma complCoe_cont_right {M N : Type*}
    [AddCommGroup M] [Module ℂ M] [TopologicalSpace M]
    [AddCommGroup N] [Module ℂ N] [UniformSpace N]
    [IsUniformAddGroup N] [ContinuousSMul ℂ N] [LocallyConvexSpace ℝ N]
    (m₀ : M) :
    Continuous (fun n : N => complCoeLM M N (m₀ ⊗ₜ[ℂ] n)) := by
  have : PolynormableSpace ℂ N := polynormableSpace_complex N
  have hN := PolynormableSpace.withSeminorms ℂ N
  have hP := projTensorPre_withSeminorms M N
  let f : N →ₗ[ℂ] ProjTensorPre M N :=
    { toFun := fun n => ProjTensorPre.ofTensor (m₀ ⊗ₜ[ℂ] n)
      map_add' := fun n₁ n₂ => congrArg ProjTensorPre.ofTensor (TensorProduct.tmul_add m₀ n₁ n₂)
      map_smul' := fun c n => congrArg ProjTensorPre.ofTensor (TensorProduct.tmul_smul c m₀ n) }
  have hf_cont : Continuous f := by
    refine WithSeminorms.continuous_of_isBounded hN hP f fun pq => ?_
    let c : ℝ≥0 := Real.toNNReal (pq.1.1 m₀)
    refine ⟨{pq.2}, c, fun n => ?_⟩
    have hle := projTensorSeminorm_tmul_le pq.1.1 pq.2.1 m₀ n
    have hc : (c : ℝ) = pq.1.1 m₀ := Real.coe_toNNReal _ (apply_nonneg pq.1.1 m₀)
    rw [Seminorm.comp_apply, smul_apply, NNReal.smul_def, smul_eq_mul,
      Finset.sup_singleton, hc]
    exact hle
  exact (UniformSpace.Completion.continuous_coe (ProjTensorPre M N)).comp hf_cont

private theorem solved :
    ∀ {A M N : Type*}
    [Ring A] [Algebra ℂ A]
    [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [ContinuousSMul ℂ A]
    [LocallyConvexSpace ℝ A] [FirstCountableTopology A] [CompleteSpace A] [T2Space A]
    [AddCommGroup M] [Module ℂ M] [Module Aᵐᵒᵖ M] [IsScalarTower ℂ Aᵐᵒᵖ M]
    [UniformSpace M] [IsUniformAddGroup M] [ContinuousSMul ℂ M]
    [LocallyConvexSpace ℝ M] [FirstCountableTopology M] [CompleteSpace M] [T2Space M]
    [ContinuousSMul Aᵐᵒᵖ M]
    [AddCommGroup N] [Module ℂ N] [Module A N] [IsScalarTower ℂ A N]
    [UniformSpace N] [IsUniformAddGroup N] [ContinuousSMul ℂ N]
    [LocallyConvexSpace ℝ N] [FirstCountableTopology N] [CompleteSpace N] [T2Space N]
    [ContinuousSMul A N]
    [Module.Finite Aᵐᵒᵖ M] [Module.Projective Aᵐᵒᵖ M],
    Function.Bijective (canonTensorMap A M N) := by
  intro A M N
  intros
  obtain ⟨k, m, φ, hφ_right, hφ_recon⟩ := exists_continuous_dual_basis A M
  have : PolynormableSpace ℂ N := polynormableSpace_complex N
  have hN := PolynormableSpace.withSeminorms ℂ N
  have hP := projTensorPre_withSeminorms M N
  let B : Fin k → M →ₗ[ℂ] N →ₗ[ℂ] N := fun i =>
    { toFun := fun x =>
        { toFun := fun n => φ i x • n
          map_add' := fun n₁ n₂ => smul_add _ _ _
          map_smul' := fun c n => by
            rw [RingHom.id_apply]
            calc
              φ i x • (c • n) = φ i x • (algebraMap ℂ A c • n) := by rw [algebraMap_smul]
              _ = (φ i x * algebraMap ℂ A c) • n := (mul_smul _ _ _).symm
              _ = (algebraMap ℂ A c * φ i x) • n := by rw [Algebra.commutes]
              _ = algebraMap ℂ A c • (φ i x • n) := mul_smul _ _ _
              _ = c • (φ i x • n) := algebraMap_smul A c _ }
      map_add' := fun x₁ x₂ => by
        ext n
        simp only [map_add, add_smul, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
      map_smul' := fun c x => by
        ext n
        simp only [map_smul, RingHom.id_apply, LinearMap.smul_apply, LinearMap.coe_mk,
          AddHom.coe_mk, smul_assoc] }
  let f_coord : Fin k → ProjTensorPre M N →ₗ[ℂ] N := fun i =>
    (TensorProduct.lift (B i)).comp (ProjTensorPre.preToTensor).toLinearMap
  have hf_coord_cont : ∀ i : Fin k, Continuous (f_coord i) := by
    intro i
    have hB_cont : Continuous (fun p : M × N => B i p.1 p.2) :=
      ((φ i).continuous.comp continuous_fst).smul continuous_snd
    refine WithSeminorms.continuous_of_isBounded hP hN (f_coord i) fun q => ?_
    obtain ⟨pM, hpM, qN, hqN, hbd⟩ := continuous_bilinear_seminorm_bound (B i) hB_cont q.1 q.2
    refine ⟨{(⟨pM, hpM⟩, ⟨qN, hqN⟩)}, 1, fun z => ?_⟩
    simp only [Finset.sup_singleton, one_smul]
    exact projTensorSeminorm_lift_le pM qN q.1 (B i) hbd z.toTensor
  let f_pre : ProjTensorPre M N →L[ℂ] (Fin k → N) :=
    ContinuousLinearMap.pi fun i => ⟨f_coord i, hf_coord_cont i⟩
  have hf_add_cont : ∀ i, Continuous (f_coord i).toAddMonoidHom := hf_coord_cont
  let B_compl_coord_add : Fin k → ProjTensorProd M N →+ N := fun i =>
    (f_coord i).toAddMonoidHom.extension (hf_add_cont i)
  have hB_compl_coord_smul : ∀ (i : Fin k) (c : ℂ) (x : ProjTensorProd M N),
      B_compl_coord_add i (c • x) = c • B_compl_coord_add i x := by
    intro i c x
    refine UniformSpace.Completion.induction_on x ?_ ?_
    · exact isClosed_eq
        ((AddMonoidHom.continuous_extension (f_coord i).toAddMonoidHom (hf_add_cont i)).comp
          (continuous_const_smul c))
        ((continuous_const_smul c).comp
          (AddMonoidHom.continuous_extension (f_coord i).toAddMonoidHom (hf_add_cont i)))
    · intro z
      rw [← UniformSpace.Completion.coe_smul c z]
      dsimp only [B_compl_coord_add]
      rw [AddMonoidHom.extension_coe (f_coord i).toAddMonoidHom (hf_add_cont i),
        AddMonoidHom.extension_coe (f_coord i).toAddMonoidHom (hf_add_cont i)]
      exact (f_coord i).map_smul c z
  let B_compl : ProjTensorProd M N →L[ℂ] (Fin k → N) :=
    ContinuousLinearMap.pi fun i =>
      { toLinearMap :=
          { toFun := B_compl_coord_add i
            map_add' := (B_compl_coord_add i).map_add
            map_smul' := hB_compl_coord_smul i }
        cont := AddMonoidHom.continuous_extension (f_coord i).toAddMonoidHom (hf_add_cont i) }
  have hker : closedBalancedSubmodule A M N ≤ LinearMap.ker B_compl.toLinearMap := by
    have hclosed_ker : IsClosed (LinearMap.ker B_compl.toLinearMap : Set (ProjTensorProd M N)) :=
      isClosed_singleton.preimage B_compl.continuous
    refine Submodule.topologicalClosure_minimal _ ?_ hclosed_ker
    rw [Submodule.map_le_iff_le_comap]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨m₀, a, n₀, rfl⟩
    change B_compl (complCoeLM M N ((MulOpposite.op a • m₀) ⊗ₜ[ℂ] n₀ - m₀ ⊗ₜ[ℂ] (a • n₀))) = 0
    ext i
    have hval : (B_compl (complCoeLM M N
        ((MulOpposite.op a • m₀) ⊗ₜ[ℂ] n₀ - m₀ ⊗ₜ[ℂ] (a • n₀)))) i =
        f_coord i (ProjTensorPre.ofTensor ((MulOpposite.op a • m₀) ⊗ₜ[ℂ] n₀ - m₀ ⊗ₜ[ℂ] (a • n₀))) := by
      change B_compl_coord_add i _ = _
      exact AddMonoidHom.extension_coe (f_coord i).toAddMonoidHom (hf_add_cont i) _
    rw [hval]
    change TensorProduct.lift (B i) ((MulOpposite.op a • m₀) ⊗ₜ[ℂ] n₀ - m₀ ⊗ₜ[ℂ] (a • n₀)) = 0
    simp only [map_sub, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk, B,
      hφ_right i a m₀, mul_smul, sub_self]
  let B_bar : ProjModTensor A M N →L[ℂ] (Fin k → N) :=
    (closedBalancedSubmodule A M N).liftQL B_compl hker
  let θ : (Fin k → N) →ₗ[ℂ] AlgModTensor A M N :=
    { toFun := fun v => (balancedSubmodule A M N).mkQ (∑ i, m i ⊗ₜ[ℂ] v i)
      map_add' := fun v₁ v₂ => by
        rw [← map_add]
        congr 1
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => TensorProduct.tmul_add (m i) (v₁ i) (v₂ i)
      map_smul' := fun c v => by
        rw [RingHom.id_apply, ← LinearMap.map_smul]
        congr 1
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => TensorProduct.tmul_smul c (m i) (v i) }
  let inv : ProjModTensor A M N →ₗ[ℂ] AlgModTensor A M N := θ.comp B_bar.toLinearMap
  have hleft : ∀ y : AlgModTensor A M N, inv (canonTensorMap A M N y) = y := by
    have hcanon : ∀ z : M ⊗[ℂ] N, canonTensorMap A M N ((balancedSubmodule A M N).mkQ z) =
        (closedBalancedSubmodule A M N).mkQL (complCoeLM M N z) := fun _ => rfl
    have hB_z : ∀ z : M ⊗[ℂ] N, B_bar ((closedBalancedSubmodule A M N).mkQL (complCoeLM M N z)) =
        f_pre (ProjTensorPre.ofTensor z) := fun z => by
      ext i
      rw [Submodule.liftQL_apply]
      change B_compl_coord_add i ((ProjTensorPre.ofTensor z : ProjTensorPre M N) :
        ProjTensorProd M N) = f_coord i (ProjTensorPre.ofTensor z)
      exact AddMonoidHom.extension_coe (f_coord i).toAddMonoidHom (hf_add_cont i) _
    intro y
    induction y using Submodule.Quotient.induction_on with | _ z =>
    change θ (B_bar (canonTensorMap A M N ((balancedSubmodule A M N).mkQ z))) = _
    rw [hcanon z, hB_z z]
    induction z using TensorProduct.induction_on with
    | zero =>
      change θ (f_pre 0) = _
      rw [map_zero, map_zero, Submodule.Quotient.mk_zero]
    | tmul m₀ n₀ =>
      have hf0 : f_pre (ProjTensorPre.ofTensor (m₀ ⊗ₜ[ℂ] n₀)) = fun i => φ i m₀ • n₀ := by
        ext i
        change TensorProduct.lift (B i) (m₀ ⊗ₜ[ℂ] n₀) = φ i m₀ • n₀
        simp [B]
      rw [hf0]
      change (balancedSubmodule A M N).mkQ (∑ i, m i ⊗ₜ[ℂ] (φ i m₀ • n₀)) =
        (balancedSubmodule A M N).mkQ (m₀ ⊗ₜ[ℂ] n₀)
      have hm₀ : m₀ ⊗ₜ[ℂ] n₀ = ∑ i, (MulOpposite.op (φ i m₀) • m i) ⊗ₜ[ℂ] n₀ := by
        conv_lhs => rw [← hφ_recon m₀]
        rw [TensorProduct.sum_tmul]
      rw [hm₀, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      symm
      change Submodule.Quotient.mk ((MulOpposite.op (φ i m₀) • m i) ⊗ₜ[ℂ] n₀) =
        Submodule.Quotient.mk (m i ⊗ₜ[ℂ] (φ i m₀ • n₀))
      rw [Submodule.Quotient.eq]
      exact Submodule.subset_span ⟨m i, φ i m₀, n₀, rfl⟩
    | add z₁ z₂ ih₁ ih₂ =>
      have hadd : ProjTensorPre.ofTensor (z₁ + z₂) =
          ProjTensorPre.ofTensor z₁ + ProjTensorPre.ofTensor z₂ := rfl
      rw [hadd, map_add, map_add, ih₁, ih₂]
      change (balancedSubmodule A M N).mkQ z₁ + (balancedSubmodule A M N).mkQ z₂ =
        (balancedSubmodule A M N).mkQ (z₁ + z₂)
      exact (map_add _ z₁ z₂).symm
  have hright : ∀ x : ProjModTensor A M N, canonTensorMap A M N (inv x) = x := by
    let J : (Fin k → N) →L[ℂ] ProjModTensor A M N :=
      { toFun := fun v => ∑ i, (closedBalancedSubmodule A M N).mkQL (complCoeLM M N (m i ⊗ₜ[ℂ] v i))
        map_add' := fun v₁ v₂ => by
          simp only [Pi.add_apply, TensorProduct.tmul_add, map_add, Finset.sum_add_distrib]
        map_smul' := fun c v => by
          simp only [Pi.smul_apply, RingHom.id_apply, TensorProduct.tmul_smul, map_smul,
            Finset.smul_sum]
        cont := continuous_finsetSum _ fun i _ =>
          ((closedBalancedSubmodule A M N).mkQL.continuous).comp
            ((complCoe_cont_right (m i)).comp (continuous_apply i)) }
    have hcomp_eq : ∀ x : ProjModTensor A M N, canonTensorMap A M N (inv x) = J (B_bar x) := by
      intro x
      change (closedBalancedSubmodule A M N).mkQL (complCoeLM M N (∑ i, m i ⊗ₜ[ℂ] B_bar x i)) =
        ∑ i, (closedBalancedSubmodule A M N).mkQL (complCoeLM M N (m i ⊗ₜ[ℂ] B_bar x i))
      rw [map_sum, map_sum]
    have : T2Space (ProjModTensor A M N) := projModTensor_t2Space A M N
    have hcompl_id : ∀ y : ProjTensorProd M N,
        J (B_bar ((closedBalancedSubmodule A M N).mkQL y)) =
          (closedBalancedSubmodule A M N).mkQL y := by
      intro y
      refine UniformSpace.Completion.induction_on y ?_ ?_
      · exact isClosed_eq
          (J.continuous.comp (B_bar.continuous.comp (closedBalancedSubmodule A M N).mkQL.continuous))
          (closedBalancedSubmodule A M N).mkQL.continuous
      · intro z
        change J (B_bar ((closedBalancedSubmodule A M N).mkQL (complCoeLM M N z.toTensor))) =
          (closedBalancedSubmodule A M N).mkQL (complCoeLM M N z.toTensor)
        rcases z with ⟨z⟩
        have hcanon : (closedBalancedSubmodule A M N).mkQL (complCoeLM M N z) =
            canonTensorMap A M N ((balancedSubmodule A M N).mkQ z) := rfl
        have hJ_eq : J (B_bar (canonTensorMap A M N ((balancedSubmodule A M N).mkQ z))) =
            canonTensorMap A M N (inv (canonTensorMap A M N ((balancedSubmodule A M N).mkQ z))) :=
          (hcomp_eq (canonTensorMap A M N ((balancedSubmodule A M N).mkQ z))).symm
        rw [hcanon, hJ_eq, hleft]
    intro x
    induction x using Submodule.Quotient.induction_on with | _ y =>
    rw [hcomp_eq]
    exact hcompl_id y
  exact ⟨Function.LeftInverse.injective hleft, Function.RightInverse.surjective hright⟩

end MainTheorem

end OMA.S_mo_348679

theorem OMA.solution : type_of% @OMA.S_mo_348679.main :=
  @OMA.S_mo_348679.solved
