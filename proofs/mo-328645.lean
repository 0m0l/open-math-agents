import OMAStatements.S_mo_328645
import Mathlib

namespace OMA.S_mo_328645_proof

open Filter Topology
open scoped InnerProductSpace

private lemma norm_smul_le_of_cstarModule {A E : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NormedAddCommGroup E] [NormedSpace ℂ E] [Module A E] [CStarModule A E]
    (a : A) (x : E) : ‖a • x‖ ≤ ‖a‖ * ‖x‖ := by
  have h1 : ‖a • x‖ ^ 2 = ‖⟪a • x, a • x⟫_A‖ := CStarModule.norm_sq_eq A
  have h2 : ⟪a • x, a • x⟫_A = a * ⟪x, x⟫_A * star a := by
    rw [CStarModule.inner_op_smul_right, CStarModule.inner_op_smul_left, mul_assoc]
  have h3 : ‖a • x‖ ^ 2 ≤ (‖a‖ * ‖x‖) ^ 2 := by
    rw [h1, h2]
    calc ‖a * ⟪x, x⟫_A * star a‖
        ≤ ‖a * ⟪x, x⟫_A‖ * ‖star a‖ := norm_mul_le _ _
      _ ≤ (‖a‖ * ‖⟪x, x⟫_A‖) * ‖star a‖ := by gcongr; exact norm_mul_le _ _
      _ = ‖a‖ * ‖x‖ ^ 2 * ‖a‖ := by rw [norm_star, ← CStarModule.norm_sq_eq A]
      _ = (‖a‖ * ‖x‖) ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (by decide : 2 ≠ 0)).mp h3

private lemma continuous_smul_const_of_cstarModule {A E : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NormedAddCommGroup E] [NormedSpace ℂ E] [Module A E] [CStarModule A E]
    (a : A) : Continuous (fun x : E => a • x) := by
  refine (LipschitzWith.of_dist_le_mul (K := ‖a‖₊) fun x y => ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, ← smul_sub, coe_nnnorm]
  exact norm_smul_le_of_cstarModule a (x - y)

private lemma closure_graph_zero_mem {A E : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NormedAddCommGroup E] [NormedSpace ℂ E] [Module A E] [CStarModule A E]
    {dom : Submodule A E} (T : dom →ₗ[A] E) :
    ((0 : E), (0 : E)) ∈ closure (OMA.S_mo_328645.graph T) := by
  refine subset_closure ?_
  refine ⟨0, ?_⟩
  simp

private lemma closure_graph_add_mem {A E : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NormedAddCommGroup E] [NormedSpace ℂ E] [Module A E] [CStarModule A E]
    {dom : Submodule A E} (T : dom →ₗ[A] E) {p q : E × E}
    (hp : p ∈ closure (OMA.S_mo_328645.graph T))
    (hq : q ∈ closure (OMA.S_mo_328645.graph T)) :
    p + q ∈ closure (OMA.S_mo_328645.graph T) := by
  rw [mem_closure_iff_seq_limit] at hp hq ⊢
  obtain ⟨u, hu_mem, hu_lim⟩ := hp
  obtain ⟨v, hv_mem, hv_lim⟩ := hq
  refine ⟨fun n => u n + v n, fun n => ?_, hu_lim.add hv_lim⟩
  obtain ⟨x, hx⟩ := hu_mem n
  obtain ⟨y, hy⟩ := hv_mem n
  refine ⟨x + y, ?_⟩
  dsimp only at hx hy ⊢
  rw [← hx, ← hy]
  simp [Prod.mk_add_mk]

private lemma closure_graph_sub_mem {A E : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NormedAddCommGroup E] [NormedSpace ℂ E] [Module A E] [CStarModule A E]
    {dom : Submodule A E} (T : dom →ₗ[A] E) {p q : E × E}
    (hp : p ∈ closure (OMA.S_mo_328645.graph T))
    (hq : q ∈ closure (OMA.S_mo_328645.graph T)) :
    p - q ∈ closure (OMA.S_mo_328645.graph T) := by
  rw [mem_closure_iff_seq_limit] at hp hq ⊢
  obtain ⟨u, hu_mem, hu_lim⟩ := hp
  obtain ⟨v, hv_mem, hv_lim⟩ := hq
  refine ⟨fun n => u n - v n, fun n => ?_, hu_lim.sub hv_lim⟩
  obtain ⟨x, hx⟩ := hu_mem n
  obtain ⟨y, hy⟩ := hv_mem n
  refine ⟨x - y, ?_⟩
  dsimp only at hx hy ⊢
  rw [← hx, ← hy]
  simp [Prod.mk_sub_mk]

private lemma closure_graph_smul_mem {A E : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NormedAddCommGroup E] [NormedSpace ℂ E] [Module A E] [CStarModule A E]
    {dom : Submodule A E} (T : dom →ₗ[A] E) (a : A) {p : E × E}
    (hp : p ∈ closure (OMA.S_mo_328645.graph T)) :
    a • p ∈ closure (OMA.S_mo_328645.graph T) := by
  rw [mem_closure_iff_seq_limit] at hp ⊢
  obtain ⟨u, hu_mem, hu_lim⟩ := hp
  have hcont : Continuous (fun q : E × E => a • q) :=
    ((continuous_smul_const_of_cstarModule a).comp continuous_fst).prodMk
      ((continuous_smul_const_of_cstarModule a).comp continuous_snd)
  refine ⟨fun n => a • u n, fun n => ?_, (hcont.tendsto p).comp hu_lim⟩
  obtain ⟨x, hx⟩ := hu_mem n
  refine ⟨a • x, ?_⟩
  dsimp only at hx ⊢
  rw [← hx]
  simp

private lemma eq_zero_of_zero_mem_closure_graph {A E : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NormedAddCommGroup E] [NormedSpace ℂ E] [Module A E] [CStarModule A E]
    {dom : Submodule A E} (T : dom →ₗ[A] E)
    (hadj : Dense (OMA.S_mo_328645.adjointDomain T)) {w : E}
    (hw : ((0 : E), w) ∈ closure (OMA.S_mo_328645.graph T)) : w = 0 := by
  rw [mem_closure_iff_seq_limit] at hw
  obtain ⟨u, hu_mem, hu_lim⟩ := hw
  have h_fst : Tendsto (fun n => (u n).1) atTop (𝓝 (0 : E)) :=
    (continuous_fst.tendsto (0, w)).comp hu_lim
  have h_snd : Tendsto (fun n => (u n).2) atTop (𝓝 w) :=
    (continuous_snd.tendsto (0, w)).comp hu_lim
  have h_inner_adj : ∀ y ∈ OMA.S_mo_328645.adjointDomain T, ⟪w, y⟫_A = 0 := by
    rintro y ⟨z, hz⟩
    have h_eq : ∀ n, ⟪(u n).2, y⟫_A = ⟪(u n).1, z⟫_A := by
      intro n
      obtain ⟨x, hx⟩ := hu_mem n
      rw [← hx]
      exact hz x
    have h_lim1 : Tendsto (fun n => ⟪(u n).2, y⟫_A) atTop (𝓝 ⟪w, y⟫_A) :=
      (CStarModule.continuous_inner.tendsto (w, y)).comp (h_snd.prodMk_nhds tendsto_const_nhds)
    have h_lim2 : Tendsto (fun n => ⟪(u n).1, z⟫_A) atTop (𝓝 (0 : A)) := by
      have h0 : Tendsto (fun n => ⟪(u n).1, z⟫_A) atTop (𝓝 ⟪(0 : E), z⟫_A) :=
        (CStarModule.continuous_inner.tendsto ((0 : E), z)).comp
          (h_fst.prodMk_nhds tendsto_const_nhds)
      simpa [CStarModule.inner_zero_left] using h0
    have h_lim1' : Tendsto (fun n => ⟪(u n).2, y⟫_A) atTop (𝓝 (0 : A)) := by
      simpa [h_eq] using h_lim2
    exact tendsto_nhds_unique h_lim1 h_lim1'
  have h_closed : IsClosed {y : E | ⟪w, y⟫_A = 0} :=
    isClosed_eq (CStarModule.continuous_inner.comp (continuous_const.prodMk continuous_id))
      continuous_const
  have h_all : ∀ y : E, ⟪w, y⟫_A = 0 := by
    have hsub : closure (OMA.S_mo_328645.adjointDomain T) ⊆ {y : E | ⟪w, y⟫_A = 0} :=
      closure_minimal h_inner_adj h_closed
    rw [hadj.closure_eq] at hsub
    exact fun y => hsub (Set.mem_univ y)
  exact (CStarModule.inner_self (A := A)).mp (h_all w)

private lemma closure_graph_unique {A E : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NormedAddCommGroup E] [NormedSpace ℂ E] [Module A E] [CStarModule A E]
    {dom : Submodule A E} (T : dom →ₗ[A] E)
    (hadj : Dense (OMA.S_mo_328645.adjointDomain T)) {x y₁ y₂ : E}
    (h1 : (x, y₁) ∈ closure (OMA.S_mo_328645.graph T))
    (h2 : (x, y₂) ∈ closure (OMA.S_mo_328645.graph T)) : y₁ = y₂ := by
  have hsub : ((0 : E), y₁ - y₂) ∈ closure (OMA.S_mo_328645.graph T) := by
    have h := closure_graph_sub_mem T h1 h2
    simpa [Prod.mk_sub_mk] using h
  exact sub_eq_zero.mp (eq_zero_of_zero_mem_closure_graph T hadj hsub)

end OMA.S_mo_328645_proof

theorem OMA.solution : type_of% @OMA.S_mo_328645.main := by
  intro A E _ _ _ _ _ _ _ _ dom T _ hadj
  let dom' : Submodule A E :=
    { carrier := {x : E | ∃ y : E, (x, y) ∈ closure (OMA.S_mo_328645.graph T)}
      zero_mem' := ⟨0, OMA.S_mo_328645_proof.closure_graph_zero_mem T⟩
      add_mem' := by
        rintro a b ⟨ya, ha⟩ ⟨yb, hb⟩
        exact ⟨ya + yb, OMA.S_mo_328645_proof.closure_graph_add_mem T ha hb⟩
      smul_mem' := by
        rintro c x ⟨y, hx⟩
        exact ⟨c • y, OMA.S_mo_328645_proof.closure_graph_smul_mem T c hx⟩ }
  let Sfun : dom' → E := fun x => Classical.choose x.2
  have hSfun : ∀ x : dom', ((x : E), Sfun x) ∈ closure (OMA.S_mo_328645.graph T) :=
    fun x => Classical.choose_spec x.2
  let S : dom' →ₗ[A] E :=
    { toFun := Sfun
      map_add' := fun x y => by
        have h1 := hSfun (x + y)
        have h2 := OMA.S_mo_328645_proof.closure_graph_add_mem T (hSfun x) (hSfun y)
        exact OMA.S_mo_328645_proof.closure_graph_unique T hadj h1 h2
      map_smul' := fun c x => by
        have h1 := hSfun (c • x)
        have h2 := OMA.S_mo_328645_proof.closure_graph_smul_mem T c (hSfun x)
        exact OMA.S_mo_328645_proof.closure_graph_unique T hadj h1 h2 }
  refine ⟨dom', S, ?_⟩
  ext ⟨x, y⟩
  constructor
  · rintro ⟨u, hu⟩
    dsimp only at hu
    rw [← hu]
    exact hSfun u
  · intro hxy
    have hx : x ∈ dom' := ⟨y, hxy⟩
    refine ⟨⟨x, hx⟩, ?_⟩
    have hmem := hSfun ⟨x, hx⟩
    have hy : S ⟨x, hx⟩ = y :=
      OMA.S_mo_328645_proof.closure_graph_unique T hadj hmem hxy
    exact Prod.ext rfl hy
