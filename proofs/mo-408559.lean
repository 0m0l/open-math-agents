import OMAStatements.S_mo_408559
import Mathlib

open scoped ContDiff Manifold
open TopologicalSpace

namespace D4M408559

def T : Set ℝ := Set.range (Nat.cast : ℕ → ℝ)

lemma isClosed_T : IsClosed T := Nat.isClosedEmbedding_coe_real.isClosed_range

def Ucar : Set (ℝ × ℝ) := {p | p.2 - 1 ∉ T ∧ (p.1 < 0 ∨ p.2 ≠ 0)}

lemma isOpen_Ucar : IsOpen Ucar := by
  apply IsOpen.inter
  · exact isClosed_T.isOpen_compl.preimage (by fun_prop)
  · exact (isOpen_lt continuous_fst continuous_const).union
      (isOpen_ne_fun continuous_snd continuous_const)

def U : Opens (ℝ × ℝ) := ⟨Ucar, isOpen_Ucar⟩

noncomputable def sh (x : ℝ) : ℝ := if x < 0 then 1 else 0

lemma mem_Ucar_iff (p : ℝ × ℝ) : p ∈ Ucar ↔ p.2 - sh p.1 ∉ T := by
  unfold Ucar sh T
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  split_ifs with h
  · simp [h]
  · constructor
    · rintro ⟨h1, h2⟩ ⟨n, hn⟩
      rcases h2 with h2 | h2
      · exact h h2
      · cases n with
        | zero => exact h2 (by simp at hn; linarith)
        | succ n => exact h1 ⟨n, by push_cast at hn; linarith⟩
    · intro h1
      refine ⟨fun ⟨n, hn⟩ => h1 ⟨n+1, by push_cast; linarith⟩, Or.inr fun h0 => h1 ⟨0, by simp [h0]⟩⟩

noncomputable def fp (q : U) : ℝ := q.1.1

lemma fp_smooth : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ fp :=
  (contDiff_fst.contMDiff).comp contMDiff_subtype_val

lemma fp_surj (x : U) : Function.Surjective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) fp x) := by
  have key : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) fp x (ContinuousLinearMap.fst ℝ ℝ ℝ) := by
    refine ⟨fp_smooth.continuous.continuousAt, ?_⟩
    simp only [modelWithCornersSelf_coe, Set.range_id]
    apply HasFDerivAt.hasFDerivWithinAt
    apply (hasFDerivAt_fst).congr_of_eventuallyEq
    filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℝ, ℝ × ℝ)) x] with z hz
    have h2 := (extChartAt 𝓘(ℝ, ℝ × ℝ) x).right_inv hz
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_self_apply, fp]
    simp at h2 ⊢
    have hc : ∀ q : U, chartAt (ℝ × ℝ) x q = q.1 := by
      intro q
      rw [TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_coe]
      simp [chartAt_self_eq]
    rw [hc] at h2
    exact congrArg Prod.fst h2
  rw [key.mfderiv]
  intro r
  exact ⟨(r, 0), rfl⟩

open Classical in
noncomputable def mv (b c : ℝ) (q : U) : U :=
  if h : ((b, q.1.2 - c) : ℝ × ℝ) ∈ Ucar then ⟨(b, q.1.2 - c), h⟩ else q

lemma mv_spec (a b : ℝ) (q : U) (hq : fp q = a) :
    (mv b (sh a - sh b) q).1 = (b, q.1.2 - (sh a - sh b)) := by
  have hm : ((b, q.1.2 - (sh a - sh b)) : ℝ × ℝ) ∈ Ucar := by
    rw [mem_Ucar_iff]
    have := (mem_Ucar_iff q.1).1 q.2
    unfold fp at hq
    rw [hq] at this
    have e1 : q.1.2 - (sh a - sh b) - sh b = q.1.2 - sh a := by ring
    simpa [e1] using this
  simp [mv, hm]

lemma mv_smooth (a b : ℝ) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (mv b (sh a - sh b)) (fp ⁻¹' {a}) := by
  intro q hq
  rw [← ContMDiffWithinAt.subtypeVal_comp_iff]
  have hG : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
      ((fun z : ℝ × ℝ => ((b, z.2 - (sh a - sh b)) : ℝ × ℝ)) ∘ (Subtype.val : U → ℝ × ℝ)) :=
    (ContDiff.contMDiff (by fun_prop)).comp contMDiff_subtype_val
  refine hG.contMDiffAt.contMDiffWithinAt.congr ?_ ?_
  · intro y hy
    exact mv_spec a b y hy
  · exact mv_spec a b q hq

lemma fibers (a b : ℝ) :
    OMA.S_mo_408559.AreDiffeomorphic (E := ℝ × ℝ) (fp ⁻¹' {a}) (fp ⁻¹' {b}) := by
  refine ⟨mv b (sh a - sh b), mv a (sh b - sh a), ?_, ?_, ?_, ?_, mv_smooth a b, mv_smooth b a⟩
  · intro q hq
    show fp _ = b
    simp [fp, mv_spec a b q hq]
  · intro q hq
    show fp _ = a
    simp [fp, mv_spec b a q hq]
  · intro q hq
    have h1 := mv_spec a b q hq
    have h2 := mv_spec b a (mv b (sh a - sh b) q) (by simp [fp, h1])
    apply Subtype.ext
    rw [h2, h1]
    have : fp q = a := hq
    unfold fp at this
    refine Prod.ext ?_ ?_ <;> simp [this]; ring
  · intro q hq
    have h1 := mv_spec b a q hq
    have h2 := mv_spec a b (mv a (sh b - sh a) q) (by simp [fp, h1])
    apply Subtype.ext
    rw [h2, h1]
    have : fp q = b := hq
    unfold fp at this
    refine Prod.ext ?_ ?_ <;> simp [this]; ring


lemma memγ (δ : ℝ) (hδ : 0 < δ) (t : ℝ) (ht : t ∈ Set.Icc (-1:ℝ) 1) :
    ((δ * (t^2 - 1/2), t/2) : ℝ × ℝ) ∈ Ucar := by
  obtain ⟨h1, h2⟩ := ht
  refine ⟨?_, ?_⟩
  · rintro ⟨n, hn⟩
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    simp only at hn
    linarith
  · by_cases ht0 : t = 0
    · left; subst ht0; simp only; nlinarith
    · right; simp only; intro h; apply ht0; linarith

lemma not_bundle : ¬ OMA.S_mo_408559.IsSmoothFiberBundle (E := ℝ × ℝ) (E' := ℝ) fp := by
  intro H
  obtain ⟨EF, _, _, _, F, _, _, _, e, hb, -, -⟩ := H 0
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 e.open_baseSet 0 hb
  have inB : ∀ x : ℝ, |x| < δ → x ∈ e.baseSet := fun x hx =>
    hball (by simpa [Real.dist_eq] using hx)
  let γ : Set.Icc (-1:ℝ) 1 → U := fun t => ⟨(δ * (t.1^2 - 1/2), t.1/2), memγ δ hδ t.1 t.2⟩
  have γc : Continuous γ := by
    apply Continuous.subtype_mk
    fun_prop
  have γsrc : ∀ t, γ t ∈ e.source := by
    intro t
    rw [e.source_eq]
    apply inB
    obtain ⟨h1, h2⟩ := t.2
    show |δ * (t.1^2 - 1/2)| < δ
    have ht2 : t.1^2 ≤ 1 := by nlinarith
    have ht3 : 0 ≤ t.1^2 := sq_nonneg _
    rw [abs_lt]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left ht2 hδ.le, mul_nonneg hδ.le ht3]
  have hδ2 : δ / 2 ∈ e.baseSet := inB _ (by rw [abs_lt]; constructor <;> linarith)
  let Φ : U → U := fun q => e.toOpenPartialHomeomorph.symm (δ/2, (e q).2)
  have hcont : Continuous (fun t => (Φ (γ t)).1.2) := by
    have c1 : Continuous (fun t => e (γ t)) := by
      have h := e.toOpenPartialHomeomorph.continuousOn.comp_continuous γc (fun t => γsrc t)
      simpa [Function.comp_def] using h
    have c2 : Continuous (fun t => ((δ/2, (e (γ t)).2) : ℝ × F)) := continuous_const.prodMk c1.snd
    have c3 : Continuous (fun t => Φ (γ t)) :=
      e.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous c2
        (fun t => e.mem_target.2 hδ2)
    exact continuous_snd.comp (continuous_subtype_val.comp c3)
  have endpt : ∀ t : Set.Icc (-1:ℝ) 1, (t.1 = 1 ∨ t.1 = -1) → Φ (γ t) = γ t := by
    intro t ht
    have hf : fp (γ t) = δ / 2 := by
      show δ * (t.1^2 - 1/2) = δ / 2
      rcases ht with h | h <;> rw [h] <;> ring
    show e.toOpenPartialHomeomorph.symm (δ/2, (e (γ t)).2) = γ t
    rw [← hf, e.mk_proj_snd (γsrc t)]
    exact e.toOpenPartialHomeomorph.left_inv (γsrc t)
  have m1 : (1:ℝ) ∈ Set.Icc (-1:ℝ) 1 := by norm_num
  have m2 : (-1:ℝ) ∈ Set.Icc (-1:ℝ) 1 := by norm_num
  have : PreconnectedSpace (Set.Icc (-1:ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  have ivt := intermediate_value_univ (⟨-1, m2⟩ : Set.Icc (-1:ℝ) 1) ⟨1, m1⟩ hcont
  rw [endpt ⟨-1, m2⟩ (Or.inr rfl), endpt ⟨1, m1⟩ (Or.inl rfl)] at ivt
  obtain ⟨t, ht⟩ := ivt (show (0:ℝ) ∈ Set.Icc ((-1:ℝ)/2) (1/2) by constructor <;> norm_num)
  have hp : (Φ (γ t)).1.1 = δ / 2 := e.proj_symm_apply (e.mem_target.2 hδ2)
  have hm := (Φ (γ t)).2
  change (Φ (γ t)).1 ∈ Ucar at hm
  rcases hm.2 with h | h
  · rw [hp] at h; linarith
  · exact h ht

theorem final : type_of% @OMA.S_mo_408559.main :=
  ⟨ℝ × ℝ, inferInstance, inferInstance, inferInstance, U, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, ℝ, inferInstance, inferInstance, inferInstance,
    ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, fp,
    fp_smooth, fp_surj, fibers, not_bundle⟩

end D4M408559

theorem OMA.solution : type_of% @OMA.S_mo_408559.main := D4M408559.final
