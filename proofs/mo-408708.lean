import OMAStatements.S_mo_408708
import Mathlib

open OMA.S_mo_408708

namespace OMA.P_mo_408708

open Set Projectivization Matrix

theorem part1 (P L : Type*) [Membership P L] [Configuration.ProjectivePlane P L]
    [TopologicalSpace P] [DiscreteTopology P] : ¬ ConnectedSpace P := by
  intro hc
  obtain ⟨p₁, p₂, p₃, l₁, l₂, l₃, h₁₂, -, -, h₂₂, -⟩ :=
    Configuration.ProjectivePlane.exists_config (P := P) (L := L)
  have hs := PreconnectedSpace.trivial_of_discrete (X := P)
  exact h₁₂ (by rw [Subsingleton.elim p₁ p₂]; exact h₂₂)

theorem part3 (P L : Type*) [Membership P L] [Configuration.ProjectivePlane P L]
    [TopologicalSpace P] (d : ℕ) [ChartedSpace (Fin (d + 1) → ℝ) P] : Infinite P := by
  obtain ⟨p, -⟩ := Configuration.ProjectivePlane.exists_config (P := P) (L := L)
  let e := chartAt (Fin (d + 1) → ℝ) p
  have hmem : e p ∈ e.target := e.map_source (mem_chart_source _ p)
  have hinf : e.target.Infinite := infinite_of_mem_nhds (e p) (e.open_target.mem_nhds hmem)
  rw [← e.image_source_eq_target] at hinf
  exact Set.infinite_univ_iff.1 ((hinf.of_image _).mono (subset_univ _))

variable {K : Type*} [NontriviallyNormedField K]

abbrev PP (K : Type*) [NontriviallyNormedField K] := Projectivization K (Fin 3 → K)

def piP : {w : Fin 3 → K // w ≠ 0} → PP K := fun w => Projectivization.mk K w.1 w.2

instance topP : TopologicalSpace (PP K) := TopologicalSpace.coinduced piP inferInstance

lemma continuous_piP : Continuous (piP : {w : Fin 3 → K // w ≠ 0} → PP K) :=
  continuous_coinduced_rng

lemma rep_mk (w : Fin 3 → K) (hw : w ≠ 0) : ∃ a : K, a ≠ 0 ∧ (mk K w hw).rep = a • w := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K w hw
  exact ⟨a, a.ne_zero, by rw [← ha, Units.smul_def]⟩

lemma dot_rep_mk (α w : Fin 3 → K) (hw : w ≠ 0) :
    α ⬝ᵥ (mk K w hw).rep ≠ 0 ↔ α ⬝ᵥ w ≠ 0 := by
  obtain ⟨a, ha, h⟩ := rep_mk w hw
  rw [h, dotProduct_smul, smul_eq_mul]
  exact ⟨fun h' => right_ne_zero_of_mul h', fun h' => mul_ne_zero ha h'⟩

lemma ratio_mk (α β w : Fin 3 → K) (hw : w ≠ 0) :
    β ⬝ᵥ (mk K w hw).rep / (α ⬝ᵥ (mk K w hw).rep) = β ⬝ᵥ w / (α ⬝ᵥ w) := by
  obtain ⟨a, ha, h⟩ := rep_mk w hw
  rw [h, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ ha]

lemma cont_dot (α : Fin 3 → K) : Continuous fun w : Fin 3 → K => α ⬝ᵥ w := by
  simp only [dotProduct, Fin.sum_univ_three]
  fun_prop

lemma isOpen_dot_ne (α : Fin 3 → K) : IsOpen {p : PP K | α ⬝ᵥ p.rep ≠ 0} := by
  show IsOpen ((piP (K := K)) ⁻¹' _)
  have : piP ⁻¹' {p : PP K | α ⬝ᵥ p.rep ≠ 0} = {w | α ⬝ᵥ w.1 ≠ 0} := by
    ext ⟨w, hw⟩
    exact dot_rep_mk α w hw
  rw [this]
  exact isOpen_ne_fun ((cont_dot α).comp continuous_subtype_val) continuous_const

lemma continuousOn_of_piP {X : Type*} [TopologicalSpace X] {f : PP K → X} {U : Set (PP K)}
    (hU : IsOpen U) (h : ContinuousOn (f ∘ piP) (piP ⁻¹' U)) : ContinuousOn f U := by
  rw [continuousOn_open_iff hU]
  intro t ht
  show IsOpen (piP ⁻¹' (U ∩ f ⁻¹' t))
  rw [preimage_inter]
  exact (continuousOn_open_iff (show IsOpen (piP ⁻¹' U) from hU)).1 h t ht

lemma contOn_ratio (α β : Fin 3 → K) :
    ContinuousOn (fun p : PP K => β ⬝ᵥ p.rep / (α ⬝ᵥ p.rep)) {p | α ⬝ᵥ p.rep ≠ 0} := by
  apply continuousOn_of_piP (isOpen_dot_ne α)
  refine ContinuousOn.congr (f := fun w : {w : Fin 3 → K // w ≠ 0} => β ⬝ᵥ w.1 / (α ⬝ᵥ w.1)) ?_ ?_
  · apply ContinuousOn.div ((cont_dot β).comp continuous_subtype_val).continuousOn
      ((cont_dot α).comp continuous_subtype_val).continuousOn
    intro w hw
    exact (dot_rep_mk α w.1 w.2).1 hw
  · intro w _
    exact ratio_mk α β w.1 w.2

def ell (s : K) : Fin 3 → K := ![1, s, s ^ 2]

lemma exists_ell (v w : Fin 3 → K) (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃ s : K, ell s ⬝ᵥ v ≠ 0 ∧ ell s ⬝ᵥ w ≠ 0 := by
  classical
  have ev : ∀ (u : Fin 3 → K) (s : K), (Polynomial.C (u 0) + Polynomial.C (u 1) * Polynomial.X +
      Polynomial.C (u 2) * Polynomial.X ^ 2).eval s = ell s ⬝ᵥ u := by
    intro u s
    simp [ell, dotProduct, Fin.sum_univ_three]
    ring
  have nz : ∀ u : Fin 3 → K, u ≠ 0 → (Polynomial.C (u 0) + Polynomial.C (u 1) * Polynomial.X +
      Polynomial.C (u 2) * Polynomial.X ^ 2) ≠ 0 := by
    intro u hu h
    apply hu
    have h0 := congrArg (fun p => Polynomial.coeff p 0) h
    have h1 := congrArg (fun p => Polynomial.coeff p 1) h
    have h2 := congrArg (fun p => Polynomial.coeff p 2) h
    simp [Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_X_pow] at h0 h1 h2
    funext i
    fin_cases i <;> simp [h0, h1, h2]
  by_contra hcon
  push Not at hcon
  apply mul_ne_zero (nz v hv) (nz w hw)
  apply Polynomial.eq_zero_of_infinite_isRoot
  convert Set.infinite_univ (α := K)
  ext s
  simp only [mem_setOf_eq, mem_univ, iff_true, Polynomial.IsRoot, Polynomial.eval_mul, ev]
  by_cases h : ell s ⬝ᵥ v = 0
  · simp [h]
  · simp [hcon s h]

def uvec (s : K) (x : Fin 2 → K) : Fin 3 → K := ![1 - s * x 0 - s ^ 2 * x 1, x 0, x 1]

lemma ell_uvec (s t : K) (x : Fin 2 → K) :
    ell t ⬝ᵥ uvec s x = 1 + (t - s) * x 0 + (t ^ 2 - s ^ 2) * x 1 := by
  simp [ell, uvec, dotProduct, Fin.sum_univ_three]
  ring

lemma uvec_ne (s : K) (x : Fin 2 → K) : uvec s x ≠ 0 := by
  intro h
  have := ell_uvec s s x
  rw [h, dotProduct_zero] at this
  simp at this

def e1 : Fin 3 → K := Pi.single 1 1
def e2 : Fin 3 → K := Pi.single 2 1

noncomputable def cf (s : K) (p : PP K) : Fin 2 → K :=
  ![e1 ⬝ᵥ p.rep / (ell s ⬝ᵥ p.rep), e2 ⬝ᵥ p.rep / (ell s ⬝ᵥ p.rep)]

lemma cf_mk (s : K) (w : Fin 3 → K) (hw : w ≠ 0) :
    cf s (mk K w hw) = ![e1 ⬝ᵥ w / (ell s ⬝ᵥ w), e2 ⬝ᵥ w / (ell s ⬝ᵥ w)] := by
  simp only [cf, ratio_mk]

lemma continuous_uvec (s : K) : Continuous (uvec s) := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [uvec] <;> fun_prop

noncomputable def chartP (s : K) : OpenPartialHomeomorph (PP K) (Fin 2 → K) where
  toFun := cf s
  invFun x := mk K (uvec s x) (uvec_ne s x)
  source := {p | ell s ⬝ᵥ p.rep ≠ 0}
  target := univ
  map_source' _ _ := mem_univ _
  map_target' x _ := by
    show ell s ⬝ᵥ (mk K (uvec s x) (uvec_ne s x)).rep ≠ 0
    rw [dot_rep_mk, ell_uvec]
    simp
  left_inv' p hp := by
    have hp' : ell s ⬝ᵥ p.rep ≠ 0 := hp
    have hL : ell s ⬝ᵥ p.rep = p.rep 0 + s * p.rep 1 + s ^ 2 * p.rep 2 := by
      simp [ell, dotProduct, Fin.sum_univ_three]
    have key : uvec s (cf s p) = (ell s ⬝ᵥ p.rep)⁻¹ • p.rep := by
      rw [hL] at hp' ⊢
      funext i
      fin_cases i <;> simp [uvec, cf, hL, e1, e2] <;> field_simp <;> ring
    show mk K (uvec s (cf s p)) _ = p
    conv_rhs => rw [← mk_rep p]
    rw [mk_eq_mk_iff]
    exact ⟨Units.mk0 _ (inv_ne_zero hp'), by rw [Units.smul_def, Units.val_mk0, key]⟩
  right_inv' x _ := by
    show cf s (mk K (uvec s x) _) = x
    rw [cf_mk, ell_uvec]
    funext i
    fin_cases i <;> simp [uvec, e1, e2]
  open_source := isOpen_dot_ne (ell s)
  open_target := isOpen_univ
  continuousOn_toFun := by
    refine continuousOn_pi.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · exact contOn_ratio (ell s) e1
    · exact contOn_ratio (ell s) e2
  continuousOn_invFun :=
    (continuous_piP.comp (Continuous.subtype_mk (continuous_uvec s) (fun x => uvec_ne s x))).continuousOn

noncomputable def sP (p : PP K) : K :=
  (exists_ell p.rep p.rep p.rep_nonzero p.rep_nonzero).choose

noncomputable instance chP : ChartedSpace (Fin 2 → K) (PP K) where
  atlas := range chartP
  chartAt p := chartP (sP p)
  mem_chart_source p := (exists_ell p.rep p.rep p.rep_nonzero p.rep_nonzero).choose_spec.1
  chart_mem_atlas p := mem_range_self _

instance t2P : T2Space (PP K) := by
  refine ⟨fun p q hpq => ?_⟩
  obtain ⟨s, hp, hq⟩ := exists_ell p.rep q.rep p.rep_nonzero q.rep_nonzero
  let e := chartP (K := K) s
  have hp' : p ∈ e.source := hp
  have hq' : q ∈ e.source := hq
  have hne : e p ≠ e q := fun h => hpq (e.injOn hp' hq' h)
  obtain ⟨u, v, hu, hv, hpu, hqv, huv⟩ := t2_separation hne
  refine ⟨e.source ∩ e ⁻¹' u, e.source ∩ e ⁻¹' v, e.isOpen_inter_preimage hu,
    e.isOpen_inter_preimage hv, ⟨hp', hpu⟩, ⟨hq', hqv⟩, ?_⟩
  rw [Set.disjoint_left]
  rintro x ⟨_, hx1⟩ ⟨_, hx2⟩
  exact Set.disjoint_left.1 huv hx1 hx2

lemma isPreconnected_source [ConnectedSpace K] (s : K) : IsPreconnected (chartP (K := K) s).source := by
  rw [← (chartP s).symm_image_target_eq_source]
  exact (isPreconnected_univ : IsPreconnected (univ : Set (Fin 2 → K))).image _
    (chartP s).continuousOn_symm

instance connP [ConnectedSpace K] : ConnectedSpace (PP K) := by
  rw [connectedSpace_iff_univ]
  let x0 : PP K := mk K (uvec 0 0) (uvec_ne _ _)
  refine ⟨⟨x0, mem_univ _⟩, isPreconnected_of_forall x0 fun y _ => ?_⟩
  obtain ⟨s, h1, h2⟩ := exists_ell x0.rep y.rep x0.rep_nonzero y.rep_nonzero
  exact ⟨(chartP s).source, subset_univ _, h1, h2, isPreconnected_source s⟩

instance manP : IsManifold (modelWithCornersSelf K (Fin 2 → K)) ⊤ (PP K) := by
  apply isManifold_of_contDiffOn
  rintro e e' ⟨s, rfl⟩ ⟨t, rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, inter_univ,
    preimage_id_eq, Function.comp_id, Function.id_comp, id_eq]
  have hg : ContDiffOn K ⊤ (fun x : Fin 2 → K =>
      ![x 0 / (1 + (t - s) * x 0 + (t ^ 2 - s ^ 2) * x 1),
        x 1 / (1 + (t - s) * x 0 + (t ^ 2 - s ^ 2) * x 1)])
      {x | 1 + (t - s) * x 0 + (t ^ 2 - s ^ 2) * x 1 ≠ 0} := by
    refine contDiffOn_pi.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · exact ContDiffOn.div (by fun_prop) (by fun_prop) (fun x hx => hx)
    · exact ContDiffOn.div (by fun_prop) (by fun_prop) (fun x hx => hx)
  refine (hg.mono ?_).congr ?_
  · intro x hx
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      mem_inter_iff, mem_preimage] at hx
    have h2 := hx.2
    change ell t ⬝ᵥ (mk K (uvec s x) (uvec_ne s x)).rep ≠ 0 at h2
    rw [dot_rep_mk, ell_uvec] at h2
    exact h2
  · intro x _
    rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply]
    change cf t (mk K (uvec s x) (uvec_ne s x)) = _
    rw [cf_mk, ell_uvec]
    funext i
    fin_cases i <;> simp [uvec, e1, e2]

/-! Lines -/

def lineS (v : Fin 3 → K) : Set (PP K) := {p | ∑ i : Fin 3, v i * p.rep i = 0}

lemma mem_lineS_mk (v w : Fin 3 → K) (hw : w ≠ 0) : mk K w hw ∈ lineS v ↔ v ⬝ᵥ w = 0 := by
  obtain ⟨a, ha, h⟩ := rep_mk w hw
  show v ⬝ᵥ (mk K w hw).rep = 0 ↔ _
  rw [h, dotProduct_smul, smul_eq_mul]
  exact ⟨fun h' => (mul_eq_zero.1 h').resolve_left ha, fun h' => by rw [h', mul_zero]⟩

def lw (v α β : Fin 3 → K) (t : K) : Fin 3 → K := crossProduct v (β - t • α)

lemma dot_lw (v α β γ : Fin 3 → K) (t : K) :
    γ ⬝ᵥ lw v α β t = γ ⬝ᵥ crossProduct v β - t * (γ ⬝ᵥ crossProduct v α) := by
  simp [lw, cross_apply, dotProduct, Fin.sum_univ_three]
  ring

lemma dot_lw_alpha (v α β : Fin 3 → K) (t : K) :
    α ⬝ᵥ lw v α β t = α ⬝ᵥ crossProduct v β := by
  simp [lw, cross_apply, dotProduct, Fin.sum_univ_three]
  ring

lemma dot_lw_beta (v α β : Fin 3 → K) (t : K) :
    β ⬝ᵥ lw v α β t = t * (α ⬝ᵥ crossProduct v β) := by
  simp [lw, cross_apply, dotProduct, Fin.sum_univ_three]
  ring

lemma lw_ne (v α β : Fin 3 → K) (hD : α ⬝ᵥ crossProduct v β ≠ 0) (t : K) : lw v α β t ≠ 0 := by
  intro h
  have := dot_lw_alpha v α β t
  rw [h, dotProduct_zero] at this
  exact hD this.symm

lemma lw_mem (v α β : Fin 3 → K) (hD : α ⬝ᵥ crossProduct v β ≠ 0) (t : K) :
    mk K (lw v α β t) (lw_ne v α β hD t) ∈ lineS v :=
  (mem_lineS_mk v _ _).2 (dot_self_cross _ _)

lemma continuous_lw (v α β : Fin 3 → K) : Continuous (lw v α β) := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [lw, cross_apply] <;> fun_prop

noncomputable def lchart (v α β : Fin 3 → K) (hD : α ⬝ᵥ crossProduct v β ≠ 0) :
    OpenPartialHomeomorph {p : PP K // p ∈ lineS v} K where
  toFun q := β ⬝ᵥ q.1.rep / (α ⬝ᵥ q.1.rep)
  invFun t := ⟨mk K (lw v α β t) (lw_ne v α β hD t), lw_mem v α β hD t⟩
  source := {q | α ⬝ᵥ q.1.rep ≠ 0}
  target := univ
  map_source' _ _ := mem_univ _
  map_target' t _ := by
    show α ⬝ᵥ (mk K (lw v α β t) _).rep ≠ 0
    rw [dot_rep_mk, dot_lw_alpha]
    exact hD
  left_inv' q hq := by
    obtain ⟨p, hp⟩ := q
    have hq' : α ⬝ᵥ p.rep ≠ 0 := hq
    have hp' : v ⬝ᵥ p.rep = 0 := hp
    apply Subtype.ext
    show mk K (lw v α β (β ⬝ᵥ p.rep / (α ⬝ᵥ p.rep))) _ = p
    conv_rhs => rw [← mk_rep p]
    rw [mk_eq_mk_iff_crossProduct_eq_zero]
    set t := β ⬝ᵥ p.rep / (α ⬝ᵥ p.rep) with ht
    have hb : (β - t • α) ⬝ᵥ p.rep = 0 := by
      rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, ht]
      field_simp
      ring
    rcases Configuration.ofField.crossProduct_eq_zero_of_dotProduct_eq_zero
      (a := v) (b := β - t • α) (c := lw v α β t) (d := p.rep)
      (dot_self_cross _ _) (dot_cross_self _ _) hp' hb with h | h
    · exact absurd h (lw_ne v α β hD t)
    · exact h
  right_inv' t _ := by
    show β ⬝ᵥ (mk K (lw v α β t) _).rep / (α ⬝ᵥ (mk K (lw v α β t) _).rep) = t
    rw [ratio_mk, dot_lw_alpha, dot_lw_beta]
    field_simp
  open_source := (isOpen_dot_ne α).preimage continuous_subtype_val
  open_target := isOpen_univ
  continuousOn_toFun :=
    (contOn_ratio α β).comp continuous_subtype_val.continuousOn (fun _ hq => hq)
  continuousOn_invFun := by
    apply Continuous.continuousOn
    apply Continuous.subtype_mk
    exact continuous_piP.comp (Continuous.subtype_mk (continuous_lw v α β) (lw_ne v α β hD))

lemma exists_beta (v : Fin 3 → K) (hv : v ≠ 0) (r : Fin 3 → K) (hr : v ⬝ᵥ r = 0)
    (α : Fin 3 → K) (hα : α ⬝ᵥ r ≠ 0) : ∃ β, α ⬝ᵥ crossProduct v β ≠ 0 := by
  classical
  have hc : crossProduct α v ≠ 0 := by
    intro h
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
    have key : ∀ j, (crossProduct (crossProduct α v) r) j = (α ⬝ᵥ r) * v j - (v ⬝ᵥ r) * α j := by
      intro j
      fin_cases j <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring
    have := key i
    rw [h, hr] at this
    simp [cross_apply] at this
    rcases this with h' | h'
    · exact hα h'
    · exact hi h'
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hc
  refine ⟨Pi.single i 1, ?_⟩
  have : α ⬝ᵥ crossProduct v (Pi.single i 1) = (crossProduct α v) i := by
    fin_cases i <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring
  rw [this]
  exact hi

lemma exists_lchart (v : Fin 3 → K) (hv : v ≠ 0) (x y : PP K) (hx : x ∈ lineS v) :
    ∃ α β : Fin 3 → K, ∃ _ : α ⬝ᵥ crossProduct v β ≠ 0, α ⬝ᵥ x.rep ≠ 0 ∧ α ⬝ᵥ y.rep ≠ 0 := by
  obtain ⟨s, h1, h2⟩ := exists_ell x.rep y.rep x.rep_nonzero y.rep_nonzero
  obtain ⟨β, hβ⟩ := exists_beta v hv x.rep hx (ell s) h1
  exact ⟨ell s, β, hβ, h1, h2⟩

noncomputable def lineCS (v : Fin 3 → K) (hv : v ≠ 0) :
    ChartedSpace K {p : PP K // p ∈ lineS v} where
  atlas := {e | ∃ α β : Fin 3 → K, ∃ h : α ⬝ᵥ crossProduct v β ≠ 0, e = lchart v α β h}
  chartAt q := lchart v (exists_lchart v hv q.1 q.1 q.2).choose
    (exists_lchart v hv q.1 q.1 q.2).choose_spec.choose
    (exists_lchart v hv q.1 q.1 q.2).choose_spec.choose_spec.choose
  mem_chart_source q := (exists_lchart v hv q.1 q.1 q.2).choose_spec.choose_spec.choose_spec.1
  chart_mem_atlas q := ⟨_, _, _, rfl⟩

theorem lineMan (v : Fin 3 → K) (hv : v ≠ 0) :
    letI := lineCS v hv
    IsManifold (modelWithCornersSelf K K) ⊤ {p : PP K // p ∈ lineS v} := by
  letI := lineCS v hv
  apply isManifold_of_contDiffOn
  rintro e e' ⟨α, β, h, rfl⟩ ⟨α', β', h', rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, inter_univ,
    preimage_id_eq, Function.comp_id, Function.id_comp, id_eq]
  have hg : ContDiffOn K ⊤ (fun t : K =>
      (β' ⬝ᵥ crossProduct v β - t * (β' ⬝ᵥ crossProduct v α)) /
        (α' ⬝ᵥ crossProduct v β - t * (α' ⬝ᵥ crossProduct v α)))
      {t | α' ⬝ᵥ crossProduct v β - t * (α' ⬝ᵥ crossProduct v α) ≠ 0} :=
    ContDiffOn.div (by fun_prop) (by fun_prop) (fun t ht => ht)
  refine (hg.mono ?_).congr ?_
  · intro t ht
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      mem_inter_iff, mem_preimage] at ht
    have h2 := ht.2
    change α' ⬝ᵥ (mk K (lw v α β t) (lw_ne v α β h t)).rep ≠ 0 at h2
    rw [dot_rep_mk, dot_lw] at h2
    exact h2
  · intro t _
    rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply]
    change β' ⬝ᵥ (mk K (lw v α β t) (lw_ne v α β h t)).rep /
      (α' ⬝ᵥ (mk K (lw v α β t) (lw_ne v α β h t)).rep) = _
    rw [ratio_mk, dot_lw, dot_lw]

lemma exists_pt (v : Fin 3 → K) (hv : v ≠ 0) : ∃ x : PP K, x ∈ lineS v := by
  classical
  by_contra H
  push Not at H
  have hz : ∀ i : Fin 3, crossProduct v (Pi.single i 1) = 0 := by
    intro i
    by_contra hi
    exact H (mk K _ hi) ((mem_lineS_mk v _ hi).2 (dot_self_cross _ _))
  apply hv
  have a1 := congrFun (hz 0) 1
  have a2 := congrFun (hz 0) 2
  have a3 := congrFun (hz 1) 2
  simp [cross_apply] at a1 a2 a3
  funext j
  fin_cases j <;> simp_all

lemma lineInf (v : Fin 3 → K) (hv : v ≠ 0) : Infinite {p : PP K // p ∈ lineS v} := by
  obtain ⟨x0, hx0⟩ := exists_pt v hv
  obtain ⟨α, β, h, -, -⟩ := exists_lchart v hv x0 x0 hx0
  let e := lchart v α β h
  refine Infinite.of_injective e.symm fun a b hab => ?_
  have := congrArg e hab
  rwa [e.right_inv (show a ∈ e.target from mem_univ a),
    e.right_inv (show b ∈ e.target from mem_univ b)] at this

lemma line_closed (v : Fin 3 → K) : IsClosed (lineS v : Set (PP K)) := by
  rw [← isOpen_compl_iff]
  exact isOpen_dot_ne v

lemma line_conn [ConnectedSpace K] (v : Fin 3 → K) (hv : v ≠ 0) :
    IsConnected (lineS v : Set (PP K)) := by
  obtain ⟨x0, hx0⟩ := exists_pt v hv
  refine ⟨⟨x0, hx0⟩, isPreconnected_of_forall x0 fun y hy => ?_⟩
  obtain ⟨α, β, h, h1, h2⟩ := exists_lchart v hv x0 y hx0
  let e := lchart v α β h
  refine ⟨Subtype.val '' e.source, ?_, ⟨⟨x0, hx0⟩, h1, rfl⟩, ⟨⟨y, hy⟩, h2, rfl⟩, ?_⟩
  · rintro _ ⟨q, _, rfl⟩
    exact q.2
  · have h3 : IsPreconnected e.source := by
      rw [← e.symm_image_target_eq_source]
      exact (isPreconnected_univ : IsPreconnected (univ : Set K)).image _ e.continuousOn_symm
    exact h3.image _ continuous_subtype_val.continuousOn

noncomputable instance memL : Membership (PP K) (projLines K) := ⟨fun l p => p ∈ l.1⟩

noncomputable def lineOf (w : PP K) : projLines K := ⟨lineS w.rep, w.rep, w.rep_nonzero, rfl⟩

lemma orth_iff (p w : PP K) : orthogonal p w ↔ p.rep ⬝ᵥ w.rep = 0 := by
  have := orthogonal_mk p.rep_nonzero w.rep_nonzero
  rwa [mk_rep, mk_rep] at this

lemma mem_lineOf (p w : PP K) : p ∈ lineOf w ↔ p ∈ w := by
  rw [Configuration.ofField.mem_iff, orth_iff, dotProduct_comm]
  exact Iff.rfl

lemma lineOf_surj (l : projLines K) : ∃ w, lineOf w = l := by
  obtain ⟨S, v, hv, rfl⟩ := l
  refine ⟨mk K v hv, Subtype.ext ?_⟩
  obtain ⟨a, ha, h⟩ := rep_mk v hv
  ext p
  show (mk K v hv).rep ⬝ᵥ p.rep = 0 ↔ v ⬝ᵥ p.rep = 0
  rw [h, smul_dotProduct, smul_eq_mul]
  exact ⟨fun h' => (mul_eq_zero.1 h').resolve_left ha, fun h' => by rw [h', mul_zero]⟩

noncomputable def projPlane : Configuration.ProjectivePlane (PP K) (projLines K) := by
  classical
  choose ψ hψ using (lineOf_surj (K := K))
  have mem' : ∀ (p : PP K) (l : projLines K), p ∈ l ↔ p ∈ ψ l := fun p l => by
    conv_lhs => rw [← hψ l]
    exact mem_lineOf p (ψ l)
  have hne : ∀ {l₁ l₂ : projLines K}, l₁ ≠ l₂ → ψ l₁ ≠ ψ l₂ := fun {l₁ l₂} h e => h (by
    rw [← hψ l₁, ← hψ l₂, e])
  exact {
    exists_point := fun l => by
      obtain ⟨p, hp⟩ := Configuration.Nondegenerate.exists_point (P := PP K) (ψ l)
      exact ⟨p, by rwa [mem']⟩
    exists_line := fun p => by
      obtain ⟨w, hw⟩ := Configuration.Nondegenerate.exists_line (L := PP K) p
      exact ⟨lineOf w, by rwa [mem_lineOf]⟩
    eq_or_eq := fun {p₁ p₂ l₁ l₂} h1 h2 h3 h4 => by
      rw [mem'] at h1 h2 h3 h4
      rcases Configuration.Nondegenerate.eq_or_eq h1 h2 h3 h4 with h | h
      · exact Or.inl h
      · right
        rw [← hψ l₁, ← hψ l₂, h]
    mkPoint := fun {l₁ l₂} h => Configuration.HasPoints.mkPoint (P := PP K) (L := PP K) (hne h)
    mkPoint_ax := fun {l₁ l₂} h => by
      rw [mem', mem']
      exact Configuration.HasPoints.mkPoint_ax (hne h)
    mkLine := fun {p₁ p₂} h => lineOf (Configuration.HasLines.mkLine (P := PP K) (L := PP K) h)
    mkLine_ax := fun {p₁ p₂} h => by
      rw [mem_lineOf, mem_lineOf]
      exact Configuration.HasLines.mkLine_ax h
    exists_config := by
      obtain ⟨p₁, p₂, p₃, l₁, l₂, l₃, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ :=
        Configuration.ProjectivePlane.exists_config (P := PP K) (L := PP K)
      refine ⟨p₁, p₂, p₃, lineOf l₁, lineOf l₂, lineOf l₃, ?_⟩
      simp only [mem_lineOf]
      exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ }

end OMA.P_mo_408708

theorem OMA.solution : type_of% @OMA.S_mo_408708.main := by
  refine ⟨fun P L _ _ _ _ => OMA.P_mo_408708.part1 P L,
    fun P L _ _ _ _ _ => OMA.P_mo_408708.part1 P L,
    fun P L _ _ _ d _ => OMA.P_mo_408708.part3 P L d, ?_⟩
  intro K _ _
  refine ⟨⟨OMA.P_mo_408708.projPlane⟩, ?_, OMA.P_mo_408708.topP, OMA.P_mo_408708.chP,
    OMA.P_mo_408708.t2P, OMA.P_mo_408708.connP, OMA.P_mo_408708.manP, ?_⟩
  · rintro ⟨S, v, hv, rfl⟩
    exact OMA.P_mo_408708.lineInf v hv
  · rintro ⟨S, v, hv, rfl⟩
    exact ⟨OMA.P_mo_408708.line_closed v, OMA.P_mo_408708.line_conn v hv,
      OMA.P_mo_408708.lineCS v hv, OMA.P_mo_408708.lineMan v hv⟩
