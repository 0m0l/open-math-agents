import OMAStatements.S_mo_382825
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Tietze
import Mathlib.GroupTheory.Exponent
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Perfect
import Mathlib.Topology.Sets.VietorisTopology
import Mathlib.Tactic.Linarith

/-!
A Baire category reduction for MathOverflow 382825. The first step is
point separation by continuous characters. The other steps are the
single-function density statements, split according to the identity
component. In the proof, the admissible nonempty compacta are those
contained in no proper open subgroup.
-/

open Set TopologicalSpace Topology
open Filter
open scoped Topology

namespace OMA.R_mo_382825_R1.Hyperspace

variable {G : Type*} [CommGroup G] [TopologicalSpace G]

theorem isClosed_avoidsOpenSubgroups :
    IsClosed {K : NonemptyCompacts G | ∀ H : OpenSubgroup G, (H : Set G) ≠ univ → ¬ ((K : Set G) ⊆ (H : Set G))} := by
  have hH (H : OpenSubgroup G) :
      IsClosed {K : NonemptyCompacts G | ¬ ((K : Set G) ⊆ (H : Set G))} :=
    (NonemptyCompacts.isOpen_subsets_of_isOpen H.isOpen).isClosed_compl
  simpa only [Set.ofPred_forall] using
    (isClosed_iInter fun H : OpenSubgroup G =>
      isClosed_iInter fun _ : (H : Set G) ≠ univ => hH H)

theorem space_nonempty [CompactSpace G] : Nonempty ({K : NonemptyCompacts G //
      ∀ H : OpenSubgroup G, (H : Set G) ≠ univ → ¬ ((K : Set G) ⊆ (H : Set G))}) := by
  let K : NonemptyCompacts G := ⟨⟨univ, isCompact_univ⟩, univ_nonempty⟩
  refine ⟨⟨K, fun H hH hK => hH ?_⟩⟩
  exact Set.eq_univ_of_univ_subset hK

theorem space_compact [CompactSpace G] : CompactSpace ({K : NonemptyCompacts G //
      ∀ H : OpenSubgroup G, (H : Set G) ≠ univ → ¬ ((K : Set G) ⊆ (H : Set G))}) :=
  isCompact_iff_compactSpace.mp isClosed_avoidsOpenSubgroups.isCompact

theorem isOpen_approx (F : C(G, ℂ)) (ε : ℝ) : IsOpen ({L : NonemptyCompacts G | (∃ x ∈ (L : Set G), ε < |‖F x‖ - 1|) ∨
      ∃ χ : G →* Circle, Continuous χ ∧
        ∀ x ∈ (L : Set G), ‖(χ x : ℂ) - F x‖ < 3 * ε}) := by
  have hdev :
      IsOpen {K : NonemptyCompacts G | ∃ x ∈ (K : Set G), ε < |‖F x‖ - 1|} := by
    simpa only [Set.Nonempty, Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc] using
      (NonemptyCompacts.isOpen_inter_nonempty_of_isOpen
        (U := {x : G | ε < |‖F x‖ - 1|})
        (isOpen_lt continuous_const ((F.continuous.norm.sub continuous_const).abs)))
  have happ (χ : {χ : G →* Circle // Continuous χ}) :
      IsOpen {K : NonemptyCompacts G | ∀ x ∈ (K : Set G), ‖(χ.val x : ℂ) - F x‖ < 3 * ε} := by
    exact NonemptyCompacts.isOpen_subsets_of_isOpen
      (isOpen_lt ((continuous_subtype_val.comp χ.property).sub F.continuous).norm
        continuous_const)
  have h := hdev.union (isOpen_iUnion happ)
  convert h using 1
  ext K
  simp only [mem_ofPred_eq, mem_union, mem_iUnion, Subtype.exists]
  aesop

theorem approx_gives_kronecker [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] {K : NonemptyCompacts G}
    {D : Set C(G, ℂ)} (hD : Dense D)
    (hK : ∀ F ∈ D, ∀ n : ℕ, K ∈ {L : NonemptyCompacts G | (∃ x ∈ (L : Set G), (1 / (n + 1 : ℝ)) < |‖F x‖ - 1|) ∨
      ∃ χ : G →* Circle, Continuous χ ∧
        ∀ x ∈ (L : Set G), ‖(χ x : ℂ) - F x‖ < 3 * (1 / (n + 1 : ℝ))})
    (f : ↥(K : Set G) → Circle) (hf : Continuous f)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ χ : G →* Circle, Continuous χ ∧
      ∀ x : (K : Set G), ‖(f x : ℂ) - (χ x : ℂ)‖ < ε := by
  let fC : C((K : Set G), ℂ) := ⟨fun x => (f x : ℂ), continuous_subtype_val.comp hf⟩
  obtain ⟨F, hF⟩ := fC.exists_restrict_eq K.isCompact.isClosed
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < ε / 4 by positivity)
  let η : ℝ := 1 / (n + 1 : ℝ)
  have hη : 0 < η := by dsimp [η]; positivity
  have hn' : 4 * η < ε := by dsimp [η]; linarith
  obtain ⟨P, hPF, hPD⟩ := Metric.dense_iff.mp hD F η hη
  have point (x : G) : ‖P x - F x‖ < η := by
    have hbound : ‖P x - F x‖ ≤ dist P F := by
      rw [← dist_eq_norm]
      exact ContinuousMap.dist_apply_le_dist x
    exact hbound.trans_lt (by simpa only [Metric.mem_ball] using hPF)
  have eq_on (x : (K : Set G)) : F x = (f x : ℂ) := by
    exact congrArg (fun g : C(↥(K : Set G), ℂ) => g x) hF
  have hmod (x : (K : Set G)) : |‖P x‖ - 1| < η := by
    have h := abs_norm_sub_norm_le (P x) (F x)
    rw [show ‖F x‖ = 1 by rw [eq_on x, Circle.norm_coe]] at h
    exact h.trans_lt (point x)
  rcases hK P hPD n with ⟨x, hx, hbad⟩ | ⟨χ, hc, hclose⟩
  · exact False.elim ((not_lt_of_ge (hmod ⟨x, hx⟩).le) hbad)
  · refine ⟨χ, hc, fun x => ?_⟩
    have h1 := point x
    have h2 := hclose x x.property
    rw [eq_on x] at h1
    rw [norm_sub_rev] at h1
    calc
      ‖(f x : ℂ) - (χ x : ℂ)‖ ≤
          ‖(f x : ℂ) - P x‖ + ‖P x - (χ x : ℂ)‖ := by
        have hsum : (f x : ℂ) - (χ x : ℂ) =
            ((f x : ℂ) - P x) + (P x - (χ x : ℂ)) := by abel
        exact hsum ▸ norm_add_le ((f x : ℂ) - P x) (P x - (χ x : ℂ))
      _ < ε := by rw [norm_sub_rev (P x)]; linarith

theorem exists_from_density [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    (hApprox : ∀ (F : C(G, ℂ)) (n : ℕ),
      Dense (Subtype.val ⁻¹' {L : NonemptyCompacts G | (∃ x ∈ (L : Set G), (1 / (n + 1 : ℝ)) < |‖F x‖ - 1|) ∨
      ∃ χ : G →* Circle, Continuous χ ∧
        ∀ x ∈ (L : Set G), ‖(χ x : ℂ) - F x‖ < 3 * (1 / (n + 1 : ℝ))} : Set ({K : NonemptyCompacts G //
      ∀ H : OpenSubgroup G, (H : Set G) ≠ univ → ¬ ((K : Set G) ⊆ (H : Set G))})))
    (hPerfect : {K : {K : NonemptyCompacts G //
      ∀ H : OpenSubgroup G, (H : Set G) ≠ univ → ¬ ((K : Set G) ⊆ (H : Set G))} | Perfect (K.val : Set G)} ∈ residual ({K : NonemptyCompacts G //
      ∀ H : OpenSubgroup G, (H : Set G) ≠ univ → ¬ ((K : Set G) ⊆ (H : Set G))}))
    (hGenerates : {K : {K : NonemptyCompacts G //
      ∀ H : OpenSubgroup G, (H : Set G) ≠ univ → ¬ ((K : Set G) ⊆ (H : Set G))} | Dense (Subgroup.closure (K.val : Set G) : Set G)} ∈
      residual ({K : NonemptyCompacts G //
      ∀ H : OpenSubgroup G, (H : Set G) ≠ univ → ¬ ((K : Set G) ⊆ (H : Set G))})) :
    ∃ K : Set G, Perfect K ∧ Dense (Subgroup.closure K : Set G) ∧
      ∀ f : K → Circle, Continuous f → ∀ ε : ℝ, 0 < ε →
        ∃ χ : G →* Circle, Continuous χ ∧ ∀ x : K, ‖(f x : ℂ) - (χ x : ℂ)‖ < ε := by
  let _ := space_compact (G := G)
  let _ := space_nonempty (G := G)
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense C(G, ℂ)
  let _ : Countable D := hDc.to_subtype
  let A (a : D × ℕ) : Set ({K : NonemptyCompacts G //
      ∀ H : OpenSubgroup G, (H : Set G) ≠ univ → ¬ ((K : Set G) ⊆ (H : Set G))}) :=
    Subtype.val ⁻¹' {L : NonemptyCompacts G | (∃ x ∈ (L : Set G), (1 / (a.2 + 1 : ℝ)) < |‖a.1.val x‖ - 1|) ∨
      ∃ χ : G →* Circle, Continuous χ ∧
        ∀ x ∈ (L : Set G), ‖(χ x : ℂ) - a.1.val x‖ < 3 * (1 / (a.2 + 1 : ℝ))}
  have hAopen (a : D × ℕ) : IsOpen (A a) :=
    (isOpen_approx _ _).preimage continuous_subtype_val
  have hAdense (a : D × ℕ) : Dense (A a) := hApprox _ _
  have hA : (⋂ a, A a) ∈ residual ({K : NonemptyCompacts G //
      ∀ H : OpenSubgroup G, (H : Set G) ≠ univ → ¬ ((K : Set G) ⊆ (H : Set G))}) := by
    apply residual_of_dense_Gδ
    · exact IsGδ.iInter (fun a => (hAopen a).isGδ)
    · exact dense_iInter_of_isOpen hAopen hAdense
  have all := Filter.inter_mem (Filter.inter_mem hPerfect hGenerates) hA
  obtain ⟨K, ⟨hperf, hgen⟩, happrox⟩ := (dense_of_mem_residual all).nonempty
  refine ⟨(K.val : Set G), hperf, hgen, ?_⟩
  apply approx_gives_kronecker hD
  intro F hF n
  exact mem_iInter.mp happrox (⟨F, hF⟩, n)

section TopologicalGroup

variable [IsTopologicalGroup G]

open scoped Pointwise in
private theorem hit_word (K : NonemptyCompacts G) {x : G}
    (hx : x ∈ Subgroup.closure (K : Set G)) :
    ∀ U : Set G, IsOpen U → x ∈ U → {L : NonemptyCompacts G | ((Subgroup.closure (L : Set G) : Set G) ∩ U).Nonempty} ∈ 𝓝 K := by
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    intro U hU hxU
    have hO := NonemptyCompacts.isOpen_inter_nonempty_of_isOpen hU
    exact mem_of_superset (hO.mem_nhds ⟨x, hx, hxU⟩) fun L ⟨z, hzL, hzU⟩ =>
      ⟨z, Subgroup.subset_closure hzL, hzU⟩
  | one =>
    intro U _ hone
    exact Filter.univ_mem' fun _ => ⟨1, one_mem _, hone⟩
  | mul x y _ _ hx hy =>
    intro U hU hxyU
    have hpre : (fun p : G × G => p.1 * p.2) ⁻¹' U ∈ 𝓝 (x, y) :=
      (continuous_fst.mul continuous_snd).continuousAt (hU.mem_nhds hxyU)
    obtain ⟨V, W, hVo, hxV, hWo, hyW, hVW⟩ := mem_nhds_prod_iff'.mp hpre
    exact mem_of_superset (Filter.inter_mem (hx V hVo hxV) (hy W hWo hyW))
      (fun L ⟨⟨u, huL, huV⟩, v, hvL, hvW⟩ =>
        ⟨u * v, mul_mem huL hvL, hVW (show (u, v) ∈ V ×ˢ W from ⟨huV, hvW⟩)⟩)
  | inv x _ hx =>
    intro U hU hxU
    exact mem_of_superset (hx ((·⁻¹) ⁻¹' U) (hU.preimage continuous_inv) hxU)
      (fun L ⟨u, huL, huU⟩ => ⟨u⁻¹, inv_mem huL, huU⟩)

theorem isOpen_hit {U : Set G} (hU : IsOpen U) : IsOpen ({L : NonemptyCompacts G | ((Subgroup.closure (L : Set G) : Set G) ∩ U).Nonempty}) := by
  rw [isOpen_iff_mem_nhds]
  exact fun K ⟨x, hxK, hxU⟩ => hit_word K hxK U hU hxU

variable [CompactSpace G] [T2Space G]

theorem dense_regularClosed :
    Dense {K : {K : NonemptyCompacts G //
      ∀ H : OpenSubgroup G, (H : Set G) ≠ univ → ¬ ((K : Set G) ⊆ (H : Set G))} | ∃ U : Set G, IsOpen U ∧ (K.val : Set G) = closure U ∧
      Subgroup.closure U = ⊤} := by
  rw [dense_iff_inter_open]
  intro O hO ⟨K, hKO⟩
  have hopen := isOpen_induced_iff.mp hO
  obtain ⟨O', ho', rfl⟩ := hopen
  obtain ⟨_, ⟨U, ⟨_, _, hopenU⟩, rfl⟩, hKU, hsub⟩ :=
    NonemptyCompacts.isTopologicalBasis.exists_subset_of_mem_open hKO ho'
  have hbig : IsOpen (⋃₀ U) := isOpen_sUnion hopenU
  obtain ⟨V, hVo, hKV, hVsub⟩ :=
    K.val.isCompact.exists_isOpen_closure_subset (hbig.mem_nhdsSet.mpr hKU.1)
  let L : NonemptyCompacts G :=
    ⟨⟨closure V, isClosed_closure.isCompact⟩,
      K.val.nonempty.mono (hKV.trans subset_closure)⟩
  have hKL : (K.val : Set G) ⊆ (L : Set G) := hKV.trans subset_closure
  let L' : {K : NonemptyCompacts G //
      ∀ H : OpenSubgroup G, (H : Set G) ≠ univ → ¬ ((K : Set G) ⊆ (H : Set G))} := ⟨L, fun H hH hLH => K.property H hH (hKL.trans hLH)⟩
  have hUV : (Subgroup.closure V : Set G) ∈ 𝓝 (K.val.nonempty.some : G) :=
    mem_of_superset (hVo.mem_nhds (hKV K.val.nonempty.some_mem)) Subgroup.subset_closure
  let H : OpenSubgroup G :=
    ⟨Subgroup.closure V, (Subgroup.closure V).isOpen_of_mem_nhds hUV⟩
  have htop : (H : Set G) = univ := by
    by_contra hne
    exact K.property H hne (hKV.trans Subgroup.subset_closure)
  refine ⟨L', hsub ?_, ⟨V, hVo, rfl, ?_⟩⟩
  · refine ⟨hVsub, fun W hW => ?_⟩
    exact (hKU.2 W hW).mono (inter_subset_inter_left _ hKL)
  · apply SetLike.coe_injective
    exact htop

theorem generates_residual [SecondCountableTopology G] :
    {K : {K : NonemptyCompacts G //
      ∀ H : OpenSubgroup G, (H : Set G) ≠ univ → ¬ ((K : Set G) ⊆ (H : Set G))} | Dense (Subgroup.closure (K.val : Set G) : Set G)} ∈ residual ({K : NonemptyCompacts G //
      ∀ H : OpenSubgroup G, (H : Set G) ≠ univ → ¬ ((K : Set G) ⊆ (H : Set G))}) := by
  let _ := space_compact (G := G)
  let B := countableBasis G
  let D (U : B) : Set ({K : NonemptyCompacts G //
      ∀ H : OpenSubgroup G, (H : Set G) ≠ univ → ¬ ((K : Set G) ⊆ (H : Set G))}) := Subtype.val ⁻¹' {L : NonemptyCompacts G | ((Subgroup.closure (L : Set G) : Set G) ∩ U.val).Nonempty}
  have ho (U : B) : IsOpen (D U) :=
    (isOpen_hit (isOpen_of_mem_countableBasis U.property)).preimage continuous_subtype_val
  have hd (U : B) : Dense (D U) := by
    apply dense_regularClosed.mono
    intro K hK
    obtain ⟨V, _, heq, hgen⟩ := hK
    have htop : Subgroup.closure (K.val : Set G) = ⊤ := by
      rw [heq]
      exact top_unique (hgen ▸ Subgroup.closure_mono subset_closure)
    obtain ⟨x, hx⟩ := nonempty_of_mem_countableBasis U.property
    exact ⟨x, htop.symm ▸ Subgroup.mem_top x, hx⟩
  have hall : (⋂ U : B, D U) ∈ residual ({K : NonemptyCompacts G //
      ∀ H : OpenSubgroup G, (H : Set G) ≠ univ → ¬ ((K : Set G) ⊆ (H : Set G))}) :=
    residual_of_dense_Gδ (.iInter fun U => (ho U).isGδ) (dense_iInter_of_isOpen ho hd)
  refine mem_of_superset hall fun K hK => ?_
  apply (isBasis_countableBasis G).dense_iff.mpr
  intro U hU _
  have hu : ((Subgroup.closure (K.val : Set G) : Set G) ∩ U).Nonempty :=
    mem_iInter.mp hK (⟨U, hU⟩ : B)
  rwa [inter_comm]

omit [T2Space G] in
theorem perfectSpace_of_exponent_zero (h : Monoid.exponent G = 0) : PerfectSpace G := by
  constructor
  rw [preperfect_iff_nhds]
  intro x _ U hU
  by_contra! hn
  have hsub : U ⊆ ({x} : Set G) := fun y hy =>
    mem_singleton_iff.mpr (hn y ⟨hy, mem_univ _⟩)
  have hs : IsOpen ({x} : Set G) := isOpen_iff_mem_nhds.mpr (by
    intro y hy
    rw [mem_singleton_iff.mp hy]
    exact mem_of_superset hU hsub)
  have hone : IsOpen ({1} : Set G) := by
    have heq : (fun y : G => x * y) ⁻¹' ({x} : Set G) = {1} := by
      ext y
      change x * y = x ↔ y = 1
      constructor
      · intro hy
        exact mul_left_cancel (hy.trans (mul_one x).symm)
      · rintro rfl
        exact mul_one x
    rw [← heq]
    exact hs.preimage (continuous_const.mul continuous_id)
  let _ : DiscreteTopology G := discreteTopology_of_isOpen_singleton_one hone
  let _ : Finite G := finite_of_compact_of_discrete
  exact Monoid.exponent_ne_zero_of_finite h

open scoped Pointwise in
omit [CommGroup G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] in
theorem isOpen_neighbor {R : Set (G × G)} (hR : IsOpen R) :
    IsOpen ({L : NonemptyCompacts G | ∀ x ∈ (L : Set G), ∃ y ∈ (L : Set G), (x, y) ∈ R}) := by
  classical
  rw [isOpen_iff_mem_nhds]
  intro K hK
  let I := {a : Set G × Set G // IsOpen a.1 ∧ IsOpen a.2 ∧
    ((K : Set G) ∩ a.2).Nonempty ∧ a.1 ×ˢ a.2 ⊆ R}
  have cover : (K : Set G) ⊆ ⋃ i : I, i.val.1 := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := hK x hx
    obtain ⟨U, V, hU, hxU, hV, hyV, hp⟩ := mem_nhds_prod_iff'.mp (hR.mem_nhds hxy)
    exact mem_iUnion.mpr ⟨⟨(U, V), hU, hV, ⟨y, hy, hyV⟩, hp⟩, hxU⟩
  obtain ⟨t, ht⟩ :=
    K.isCompact.elim_finite_subcover (fun i : I => i.val.1) (fun i => i.property.1) cover
  let U := ⋃ i ∈ t, (i : I).val.1
  have hUp : IsOpen {L : NonemptyCompacts G | (L : Set G) ⊆ U} :=
    NonemptyCompacts.isOpen_subsets_of_isOpen (isOpen_biUnion fun i _ => i.property.1)
  let lower (i : I) := {L : NonemptyCompacts G | ((L : Set G) ∩ i.val.2).Nonempty}
  have hLow : IsOpen (⋂ i ∈ (t : Set I), lower i) :=
    t.finite_toSet.isOpen_biInter fun i _ =>
      NonemptyCompacts.isOpen_inter_nonempty_of_isOpen i.property.2.1
  have hneigh : {L : NonemptyCompacts G | (L : Set G) ⊆ U} ∩
      (⋂ i ∈ (t : Set I), lower i) ∈ 𝓝 K :=
    Filter.inter_mem (hUp.mem_nhds ht)
      (hLow.mem_nhds (mem_iInter.mpr fun i => mem_iInter.mpr fun _ => i.property.2.2.1))
  refine mem_of_superset hneigh ?_
  intro L ⟨hLU, hL⟩ x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hLU hx)
  obtain ⟨hit, hxi⟩ := mem_iUnion.mp hi
  obtain ⟨y, hyL, hyi⟩ := mem_iInter.mp (mem_iInter.mp hL i) hit
  exact ⟨y, hyL, i.property.2.2.2 ⟨hxi, hyi⟩⟩

theorem perfect_residual [MetrizableSpace G] [PerfectSpace G] :
    {K : {K : NonemptyCompacts G //
      ∀ H : OpenSubgroup G, (H : Set G) ≠ univ → ¬ ((K : Set G) ⊆ (H : Set G))} | Perfect (K.val : Set G)} ∈ residual ({K : NonemptyCompacts G //
      ∀ H : OpenSubgroup G, (H : Set G) ≠ univ → ¬ ((K : Set G) ⊆ (H : Set G))}) := by
  let _ := space_compact (G := G)
  let _ : MetricSpace G := TopologicalSpace.metrizableSpaceMetric G
  let R (n : ℕ) : Set (G × G) :=
    {p | p.2 ≠ p.1 ∧ dist p.2 p.1 < 1 / (n + 1 : ℝ)}
  let A (n : ℕ) : Set ({K : NonemptyCompacts G //
      ∀ H : OpenSubgroup G, (H : Set G) ≠ univ → ¬ ((K : Set G) ⊆ (H : Set G))}) := Subtype.val ⁻¹' {L : NonemptyCompacts G | ∀ x ∈ (L : Set G), ∃ y ∈ (L : Set G), (x, y) ∈ (R n)}
  have hAo (n : ℕ) : IsOpen (A n) := by
    apply IsOpen.preimage continuous_subtype_val
    exact isOpen_neighbor ((isClosed_eq continuous_snd continuous_fst).isOpen_compl.inter
      (isOpen_lt (continuous_snd.dist continuous_fst) continuous_const))
  have hAd (n : ℕ) : Dense (A n) := by
    apply dense_regularClosed.mono
    intro K hK
    obtain ⟨U, hUo, heq, _⟩ := hK
    have hp : Perfect (K.val : Set G) := heq ▸ hUo.perfect_closure
    intro x hx
    have hε : 0 < 1 / (n + 1 : ℝ) := by positivity
    obtain ⟨y, ⟨hyball, hyK⟩, hyne⟩ :=
      preperfect_iff_nhds.mp hp.acc x hx (Metric.ball x _) (Metric.ball_mem_nhds x hε)
    exact ⟨y, hyK, hyne, hyball⟩
  have hall : (⋂ n, A n) ∈ residual ({K : NonemptyCompacts G //
      ∀ H : OpenSubgroup G, (H : Set G) ≠ univ → ¬ ((K : Set G) ⊆ (H : Set G))}) :=
    residual_of_dense_Gδ (.iInter fun n => (hAo n).isGδ) (dense_iInter_of_isOpen hAo hAd)
  refine mem_of_superset hall fun K hK =>
    ⟨K.val.isCompact.isClosed, preperfect_iff_nhds.mpr ?_⟩
  intro x hx U hU
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
  obtain ⟨y, hyK, hyne, hydist⟩ := (mem_iInter.mp hK n) x hx
  exact ⟨y, ⟨hball (hydist.trans hn), hyK⟩, hyne⟩

end TopologicalGroup

end OMA.R_mo_382825_R1.Hyperspace

namespace OMA.R_mo_382825_R1

open Hyperspace

/-- The continuous characters separate a point from the identity. -/
def H1 : Prop :=
  ∀ (G : Type) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MetrizableSpace G],
    ∀ g : G, g ≠ 1 → ∃ χ : G →* Circle, Continuous χ ∧ χ g ≠ 1

/-- For a nontrivial identity component, the single-function character
approximation condition is dense among compacta that meet the complement
of each proper open subgroup. -/
def H2 : Prop :=
  ∀ (G : Type) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MetrizableSpace G],
    connectedComponent (1 : G) ≠ {1} →
    (∀ g : G, g ≠ 1 → ∃ χ : G →* Circle, Continuous χ ∧ χ g ≠ 1) →
    ∀ (F : C(G, ℂ)) (ε : ℝ), 0 < ε →
      Dense (Subtype.val ⁻¹' {L : NonemptyCompacts G | (∃ x ∈ (L : Set G), ε < |‖F x‖ - 1|) ∨
      ∃ χ : G →* Circle, Continuous χ ∧
        ∀ x ∈ (L : Set G), ‖(χ x : ℂ) - F x‖ < 3 * ε} : Set ({K : NonemptyCompacts G //
      ∀ H : OpenSubgroup G, (H : Set G) ≠ univ → ¬ ((K : Set G) ⊆ (H : Set G))}))

/-- The corresponding approximation condition when the identity component
is trivial and the ambient group has infinite exponent. -/
def H3 : Prop :=
  ∀ (G : Type) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MetrizableSpace G],
    connectedComponent (1 : G) = {1} → Monoid.exponent G = 0 →
    (∀ g : G, g ≠ 1 → ∃ χ : G →* Circle, Continuous χ ∧ χ g ≠ 1) →
    ∀ (F : C(G, ℂ)) (ε : ℝ), 0 < ε →
      Dense (Subtype.val ⁻¹' {L : NonemptyCompacts G | (∃ x ∈ (L : Set G), ε < |‖F x‖ - 1|) ∨
      ∃ χ : G →* Circle, Continuous χ ∧
        ∀ x ∈ (L : Set G), ‖(χ x : ℂ) - F x‖ < 3 * ε} : Set ({K : NonemptyCompacts G //
      ∀ H : OpenSubgroup G, (H : Set G) ≠ univ → ¬ ((K : Set G) ⊆ (H : Set G))}))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_382825.main := by
  intro hSep hConnected hDisconnected G _ _ _ _ _ hExp
  let _ : PerfectSpace G := perfectSpace_of_exponent_zero hExp
  obtain ⟨K, hp, hd, hk⟩ := exists_from_density (G := G) (by
    intro F n
    by_cases hc : connectedComponent (1 : G) = {1}
    · exact hDisconnected G hc hExp (hSep G) F _ (by positivity)
    · exact hConnected G hc (hSep G) F _ (by positivity))
      perfect_residual generates_residual
  exact ⟨K, hp, hk, hd⟩

end OMA.R_mo_382825_R1
