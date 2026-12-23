import OMAStatements.S_mo_289013
import Mathlib

open NumberField IsDedekindDomain HeightOneSpectrum RestrictedProduct Filter

namespace OMA.P289013

variable {K : Type} [Field K] [NumberField K]

theorem exists_int_close (v : HeightOneSpectrum (𝓞 K)) (x : v.adicCompletion K)
    (hx : ‖x‖ ≤ 1) :
    ∃ a : 𝓞 K, ‖x - FinitePlace.embedding v (algebraMap (𝓞 K) K a)‖ < 1 := by
  have hd : DenseRange (FinitePlace.embedding (K := K) v) := denseRange_algebraMap (K := K) v
  obtain ⟨k, hk⟩ := hd.exists_dist_lt x one_pos
  rw [dist_eq_norm] at hk
  have hk1 : ‖FinitePlace.embedding v k‖ ≤ 1 := by
    have : FinitePlace.embedding v k = x + -(x - FinitePlace.embedding v k) := by ring
    rw [this]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx (by rw [norm_neg]; exact hk.le))
  have hk2 : v.valuation K k ≤ 1 := by
    rw [← valuedAdicCompletion_eq_valuation']
    exact Valued.toNormedField.norm_le_one_iff.mp hk1
  obtain ⟨a, ha⟩ := exists_valuation_sub_lt_of_integer v hk2 1
  refine ⟨a, ?_⟩
  have ha2 : ‖FinitePlace.embedding v (algebraMap (𝓞 K) K a - k)‖ < 1 := by
    apply Valued.toNormedField.norm_lt_one_iff.mpr
    rw [FinitePlace.embedding_apply, valuedAdicCompletion_eq_valuation']
    simpa using ha
  have e : x - FinitePlace.embedding v (algebraMap (𝓞 K) K a) =
      (x - FinitePlace.embedding v k) + -(FinitePlace.embedding v (algebraMap (𝓞 K) K a - k)) := by
    rw [map_sub]; ring
  rw [e]
  exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hk (by rwa [norm_neg]))

open scoped Valued in
theorem finite_residue (v : HeightOneSpectrum (𝓞 K)) :
    Finite 𝓀[v.adicCompletion K] := by
  have hmem : ∀ a : 𝓞 K, FinitePlace.embedding v (algebraMap (𝓞 K) K a) ∈ 𝒪[v.adicCompletion K] :=
    fun a => coe_mem_adicCompletionIntegers v a
  let g : (𝓞 K ⧸ v.asIdeal) → 𝓀[v.adicCompletion K] := fun q =>
    IsLocalRing.residue _ ⟨_, hmem q.out⟩
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
    obtain ⟨a, ha⟩ := exists_int_close v x.1 (Valued.toNormedField.norm_le_one_iff.mpr x.2)
    refine ⟨Ideal.Quotient.mk _ a, ?_⟩
    have hq : (Ideal.Quotient.mk v.asIdeal a).out - a ∈ v.asIdeal := by
      rw [← Ideal.Quotient.eq]; simp
    have h2 : ‖FinitePlace.embedding v (algebraMap (𝓞 K) K ((Ideal.Quotient.mk v.asIdeal a).out - a))‖
        < 1 := by
      apply Valued.toNormedField.norm_lt_one_iff.mpr
      rw [FinitePlace.embedding_apply, valuedAdicCompletion_eq_valuation']
      exact (valuation_lt_one_iff_mem v _).mpr hq
    change IsLocalRing.residue _ _ = IsLocalRing.residue _ _
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      Valuation.Integer.not_isUnit_iff_valuation_lt_one]
    apply Valued.toNormedField.norm_lt_one_iff.mp
    have e : ((⟨_, hmem (Ideal.Quotient.mk v.asIdeal a).out⟩ - x : 𝒪[v.adicCompletion K]) :
        v.adicCompletion K) =
        FinitePlace.embedding v (algebraMap (𝓞 K) K ((Ideal.Quotient.mk v.asIdeal a).out - a)) +
          -(x.1 - FinitePlace.embedding v (algebraMap (𝓞 K) K a)) := by
      rw [map_sub, map_sub]; push_cast; ring
    rw [e]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h2 (by rwa [norm_neg]))
  exact Finite.of_surjective g hg

instance properSpace (v : HeightOneSpectrum (𝓞 K)) : ProperSpace (v.adicCompletion K) := by
  rw [Valued.integer.properSpace_iff_completeSpace_and_isDiscreteValuationRing_integer_and_finite_residueField]
  exact ⟨inferInstance, (inferInstance : IsDiscreteValuationRing (v.adicCompletionIntegers K)),
    finite_residue v⟩

theorem toNNReal_dichotomy {e : NNReal} (he : 1 < e) (m : WithZero (Multiplicative ℤ)) :
    WithZeroMulInt.toNNReal he.ne_zero m ≤ 1 ∨ e ≤ WithZeroMulInt.toNNReal he.ne_zero m := by
  by_cases hm : m ≤ 1
  · exact Or.inl ((WithZeroMulInt.toNNReal_le_one_iff he).mpr hm)
  · right
    push Not at hm
    have hm0 : m ≠ 0 := (zero_lt_one.trans hm).ne'
    have h1 : WithZero.exp (1 : ℤ) ≤ m := by
      rw [← WithZero.le_log_iff_exp_le hm0]
      have : (0 : ℤ) < WithZero.log m := by
        rw [WithZero.lt_log_iff_exp_lt hm0]; simpa using hm
      omega
    have h2 := (WithZeroMulInt.toNNReal_strictMono he).monotone h1
    have h3 : WithZeroMulInt.toNNReal he.ne_zero (WithZero.exp (1 : ℤ)) = e := by
      rw [WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
      simp [WithZero.exp]
    rwa [h3] at h2

theorem norm_le_one_of_le (v : HeightOneSpectrum (𝓞 K)) (x : v.adicCompletion K) {B : ℝ}
    (hx : ‖x‖ ≤ B) (hB : B < (Ideal.absNorm v.asIdeal : ℝ)) : ‖x‖ ≤ 1 := by
  rw [FinitePlace.norm_def] at hx ⊢
  rcases toNNReal_dichotomy (one_lt_absNorm_nnreal v) (Valued.v x) with h | h
  · exact_mod_cast h
  · exfalso
    have : ((Ideal.absNorm v.asIdeal : NNReal) : ℝ) ≤ _ := NNReal.coe_le_coe.mpr h
    have h4 : ((Ideal.absNorm v.asIdeal : NNReal) : ℝ) = (Ideal.absNorm v.asIdeal : ℝ) := by simp
    linarith

theorem finite_small_norm (B : ℝ) :
    {v : HeightOneSpectrum (𝓞 K) | (Ideal.absNorm v.asIdeal : ℝ) ≤ B}.Finite := by
  have h := Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) ⌈B⌉₊
  refine Set.Finite.of_finite_image (f := fun v : HeightOneSpectrum (𝓞 K) => v.asIdeal)
    (h.subset ?_) (fun v _ w _ hvw => HeightOneSpectrum.ext hvw)
  rintro _ ⟨v, hv, rfl⟩
  have : (Ideal.absNorm v.asIdeal : ℝ) ≤ (⌈B⌉₊ : ℝ) := le_trans hv (Nat.le_ceil B)
  exact_mod_cast this

/-- The set of finite adeles all of whose components have norm at most `B` lies in a compact
set. -/
theorem compact_finite_part (B : ℝ) :
    ∃ T : Set (FiniteAdeleRing (𝓞 K) K), IsCompact T ∧
      {x : FiniteAdeleRing (𝓞 K) K | ∀ v, ‖x v‖ ≤ B} ⊆ T := by
  set S : Set (HeightOneSpectrum (𝓞 K)) := {v | B < (Ideal.absNorm v.asIdeal : ℝ)} with hS
  have hSc : cofinite ≤ 𝓟 S := by
    rw [le_principal_iff, mem_cofinite]
    refine (finite_small_norm (K := K) B).subset ?_
    intro v hv
    simpa [hS] using hv
  let P := Πʳ v : HeightOneSpectrum (𝓞 K), [v.adicCompletion K, v.adicCompletionIntegers K]_[𝓟 S]
  have hemb : Topology.IsEmbedding ((↑) : P → Π v : HeightOneSpectrum (𝓞 K), v.adicCompletion K) :=
    isEmbedding_coe_of_principal
  have hpi : IsCompact (Set.pi Set.univ
      (fun v : HeightOneSpectrum (𝓞 K) => Metric.closedBall (0 : v.adicCompletion K) B)) :=
    isCompact_univ_pi fun v => isCompact_closedBall 0 B
  have hsub : Set.pi Set.univ
      (fun v : HeightOneSpectrum (𝓞 K) => Metric.closedBall (0 : v.adicCompletion K) B) ⊆
      Set.range ((↑) : P → Π v : HeightOneSpectrum (𝓞 K), v.adicCompletion K) := by
    intro y hy
    refine ⟨⟨y, ?_⟩, rfl⟩
    rw [eventually_principal]
    intro v hv
    have := hy v (Set.mem_univ v)
    rw [mem_closedBall_zero_iff] at this
    exact Valued.toNormedField.norm_le_one_iff.mp (norm_le_one_of_le v _ this hv)
  have hC' := (hemb.isInducing.isCompact_preimage_iff hsub).mpr hpi
  have himg := hC'.image (continuous_inclusion (R := fun v : HeightOneSpectrum (𝓞 K) => v.adicCompletion K)
    (A := fun v : HeightOneSpectrum (𝓞 K) => (v.adicCompletionIntegers K : Set (v.adicCompletion K))) hSc)
  refine ⟨_, himg, ?_⟩
  intro x hx
  refine ⟨⟨x.1, ?_⟩, ?_, rfl⟩
  · rw [eventually_principal]
    intro v hv
    exact Valued.toNormedField.norm_le_one_iff.mp (norm_le_one_of_le v _ (hx v) hv)
  · intro v _
    rw [mem_closedBall_zero_iff]
    exact hx v

omit [NumberField K] in
theorem compact_ball_inf (w : InfinitePlace K) (r : ℝ) :
    IsCompact (Metric.closedBall (0 : w.Completion) r) := by
  have hiso := InfinitePlace.Completion.isometry_extensionEmbedding w
  have hce : Topology.IsClosedEmbedding (InfinitePlace.Completion.extensionEmbedding w) :=
    hiso.isClosedEmbedding
  have : Metric.closedBall (0 : w.Completion) r =
      (InfinitePlace.Completion.extensionEmbedding w) ⁻¹' (Metric.closedBall (0 : ℂ) r) := by
    ext x
    rw [Set.mem_preimage, mem_closedBall_zero_iff, mem_closedBall_zero_iff,
      hiso.norm_map_of_map_zero (map_zero _)]
  rw [this]
  exact hce.isCompact_preimage (isCompact_closedBall 0 r)

/-- The map to the archimedean components, viewed inside a finite dimensional real space. -/
noncomputable def phi (K : Type) [Field K] [NumberField K] (n : ℕ) :
    (Fin n → AdeleRing (𝓞 K) K) →+ (Fin n → InfinitePlace K → ℂ) where
  toFun u := fun i w => InfinitePlace.Completion.extensionEmbedding w ((u i).1 w)
  map_zero' := by funext i w; exact map_zero _
  map_add' u u' := by funext i w; exact map_add _ _ _

theorem norm_phi_apply (n : ℕ) (u : Fin n → AdeleRing (𝓞 K) K) (i : Fin n) (w : InfinitePlace K) :
    ‖(u i).1 w‖ ≤ ‖phi K n u‖ := by
  rw [← (InfinitePlace.Completion.isometry_extensionEmbedding w).norm_map_of_map_zero (map_zero _)]
  exact (norm_le_pi_norm (phi K n u i) w).trans (norm_le_pi_norm (phi K n u) i)

end OMA.P289013

open OMA.P289013 in
theorem OMA.solution : type_of% @OMA.S_mo_289013.main := by
  intro K _ _ n U hU ⟨B, hB0, hB⟩
  classical
  have : T2Space (FiniteAdeleRing (𝓞 K) K) := inferInstanceAs (T2Space
    (Πʳ v : HeightOneSpectrum (𝓞 K), [v.adicCompletion K, v.adicCompletionIntegers K]))
  have : T2Space (InfiniteAdeleRing K) :=
    inferInstanceAs (T2Space ((w : InfinitePlace K) → w.Completion))
  have : T2Space (AdeleRing (𝓞 K) K) :=
    inferInstanceAs (T2Space (InfiniteAdeleRing K × FiniteAdeleRing (𝓞 K) K))
  obtain ⟨Tf, hTf, hsub⟩ := compact_finite_part (K := K) B
  let T : ℝ → Set (Fin n → AdeleRing (𝓞 K) K) := fun r =>
    Set.pi Set.univ (fun _ : Fin n =>
      (Set.pi Set.univ (fun w : InfinitePlace K => Metric.closedBall (0 : w.Completion) r)) ×ˢ Tf)
  have hT : ∀ r, IsCompact (T r) := fun r =>
    isCompact_univ_pi fun _ => (isCompact_univ_pi fun w => compact_ball_inf w r).prod hTf
  have hfin : ∀ r, ((U : Set (Fin n → AdeleRing (𝓞 K) K)) ∩ T r).Finite := by
    intro r
    have hcl : IsClosed (U : Set (Fin n → AdeleRing (𝓞 K) K)) := AddSubgroup.isClosed_of_discrete
    have hc : IsCompact ((U : Set (Fin n → AdeleRing (𝓞 K) K)) ∩ T r) := (hT r).inter_left hcl
    exact hc.finite (isDiscrete_iff_discreteTopology.mpr
      (DiscreteTopology.of_subset hU Set.inter_subset_left))
  have hmemT : ∀ r, ∀ u ∈ U, ‖phi K n u‖ ≤ r → u ∈ T r := by
    intro r u hu hr i _
    refine ⟨fun w _ => ?_, hsub (fun v => hB u hu v i)⟩
    rw [mem_closedBall_zero_iff]
    exact (norm_phi_apply n u i w).trans hr
  let s : Submodule ℤ (Fin n → AdeleRing (𝓞 K) K) := AddSubgroup.toIntSubmodule U
  let f : (Fin n → AdeleRing (𝓞 K) K) →ₗ[ℤ] (Fin n → InfinitePlace K → ℂ) :=
    (phi K n).toIntLinearMap
  let L : Submodule ℤ (Fin n → InfinitePlace K → ℂ) := s.map f
  have hLfin : ∀ r, {l : Fin n → InfinitePlace K → ℂ | l ∈ L ∧ ‖l‖ ≤ r}.Finite := by
    intro r
    refine ((hfin r).image (phi K n)).subset ?_
    rintro l ⟨⟨u, hu, rfl⟩, hl⟩
    exact ⟨u, ⟨hu, hmemT r u hu hl⟩, rfl⟩
  have hε : ∃ ε > 0, ∀ l ∈ L, ‖l‖ < ε → l = 0 := by
    let F : Finset (Fin n → InfinitePlace K → ℂ) := (hLfin 1).toFinset.filter (fun l => l ≠ 0)
    have hF : ∀ l, l ∈ F ↔ (l ∈ L ∧ ‖l‖ ≤ 1) ∧ l ≠ 0 := by
      intro l; simp [F]
    by_cases hne : F.Nonempty
    · obtain ⟨m, hm, hmin⟩ := F.exists_min_image norm hne
      have hm' := (hF m).mp hm
      refine ⟨‖m‖, norm_pos_iff.mpr hm'.2, fun l hl hlt => ?_⟩
      by_contra h0
      have : l ∈ F := (hF l).mpr ⟨⟨hl, hlt.le.trans hm'.1.2⟩, h0⟩
      exact absurd (hmin l this) (not_le.mpr hlt)
    · refine ⟨1, one_pos, fun l hl hlt => ?_⟩
      by_contra h0
      exact hne ⟨l, (hF l).mpr ⟨⟨hl, hlt.le⟩, h0⟩⟩
  have : DiscreteTopology L := by
    obtain ⟨ε, hε0, hεL⟩ := hε
    refine discreteTopology_iff_isOpen_singleton_zero.mpr
      ⟨Metric.ball 0 ε, Metric.isOpen_ball, ?_⟩
    ext x
    simp only [Set.mem_preimage, mem_ball_zero_iff, Set.mem_singleton_iff]
    constructor
    · intro h
      exact Subtype.ext (hεL x x.2 h)
    · rintro rfl
      simpa using hε0
  have hLfg : L.FG := Module.Finite.iff_fg.mp inferInstance
  have hker : (s ⊓ LinearMap.ker f).FG := by
    have hsubset : ((s ⊓ LinearMap.ker f : Submodule ℤ (Fin n → AdeleRing (𝓞 K) K)) :
        Set (Fin n → AdeleRing (𝓞 K) K)) ⊆ (U : Set (Fin n → AdeleRing (𝓞 K) K)) ∩ T 0 := by
      rintro x ⟨hxs, hxk⟩
      have hx0 : phi K n x = 0 := hxk
      exact ⟨hxs, hmemT 0 x hxs (by rw [hx0, norm_zero])⟩
    have : Finite ↥(s ⊓ LinearMap.ker f) := ((hfin 0).subset hsubset).to_subtype
    exact Module.Finite.iff_fg.mp (Module.Finite.of_finite)
  have hs : s.FG := Submodule.fg_of_fg_map_of_fg_inf_ker f hLfg hker
  rw [AddGroup.fg_iff_addSubgroup_fg, ← AddSubgroup.toIntSubmodule_toAddSubgroup U,
    ← Submodule.fg_iff_addSubgroup_fg]
  exact hs
