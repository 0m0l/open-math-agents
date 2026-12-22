import OMAStatements.S_mo_445234
import Mathlib.LinearAlgebra.Dimension.Finite

open Set CategoryTheory OMA.S_mo_445234

namespace OMA.S_mo_445234_Helper

lemma linear_maps_differences {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {P : Set (Finset V)} {G : Subgroup (V ≃ᵃⁱ[ℝ] V)}
    (hG_act : ∀ (g : G) (K : Finset V), K ∈ P → ∃ L ∈ P, ∀ x ∈ K, g.val x ∈ L)
    (g : G) {d : V} (hd : d ∈ Differences P) :
    g.val.linearIsometryEquiv d ∈ Differences P := by
  rcases hd with ⟨K, hK, x, hx, y, hy, rfl⟩
  rcases hG_act g K hK with ⟨L, hL, hKL⟩
  refine ⟨L, hL, g.val x, hKL x hx, g.val y, hKL y hy, ?_⟩
  simpa [vsub_eq_sub] using (g.val.map_vsub x y).symm

lemma finite_of_action {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {P : Set (Finset V)} {G : Subgroup (V ≃ᵃⁱ[ℝ] V)}
    (hD_fin : (Differences P).Finite)
    (hD_span : Submodule.span ℝ (Differences P) = ⊤)
    (hG_act : ∀ (g : G) (K : Finset V), K ∈ P → ∃ L ∈ P, ∀ x ∈ K, g.val x ∈ L)
    (hG_notrans : ∀ g : G, (∃ d : V, ∀ x, g.val x = x + d) → g = 1) :
    Finite G := by
  have : Finite (Differences P) := hD_fin.to_subtype
  let φ : G → (Differences P → Differences P) :=
    fun g d => ⟨g.val.linearIsometryEquiv d.1, linear_maps_differences hG_act g d.2⟩
  refine Finite.of_injective φ ?_
  intro g₁ g₂ hφ
  have hlin : ∀ v : V, g₁.val.linearIsometryEquiv v = g₂.val.linearIsometryEquiv v := by
    have hmap : g₁.val.linearIsometryEquiv.toLinearMap = g₂.val.linearIsometryEquiv.toLinearMap := by
      refine LinearMap.ext_on hD_span ?_
      intro d hd
      exact congrArg Subtype.val (congrFun hφ ⟨d, hd⟩)
    intro v
    exact LinearMap.congr_fun hmap v
  have htrans : g₁⁻¹ * g₂ = 1 := by
    apply hG_notrans
    refine ⟨(g₁⁻¹ * g₂).val 0, fun x => ?_⟩
    have hmul : ∀ y : V, g₁.val ((g₁⁻¹ * g₂).val y) = g₂.val y := by
      intro y
      have h1 : (g₁ * (g₁⁻¹ * g₂)).val y = g₂.val y := by simp
      exact h1
    have hsub : g₁.val.linearIsometryEquiv ((g₁⁻¹ * g₂).val x - (g₁⁻¹ * g₂).val 0) =
        g₁.val.linearIsometryEquiv x := by
      have h1 := g₁.val.map_vsub ((g₁⁻¹ * g₂).val x) ((g₁⁻¹ * g₂).val 0)
      have h2 := g₂.val.map_vsub x 0
      simp only [vsub_eq_sub, sub_zero, hmul] at h1 h2
      rw [h1, ← h2, hlin]
    exact eq_add_of_sub_eq (g₁.val.linearIsometryEquiv.injective hsub)
  exact eq_of_inv_mul_eq_one htrans

end OMA.S_mo_445234_Helper

theorem OMA.solution : type_of% @OMA.S_mo_445234.main := by
  classical
  intro V _ _ P G hP_inf hD_fin hD_span hG_act hG_notrans
  have hG_fin : Finite G :=
    OMA.S_mo_445234_Helper.finite_of_action hD_fin hD_span hG_act hG_notrans
  have hFD : FiniteDimensional ℂ (MonoidAlgebra ℂ G) :=
    Module.Finite.of_basis (MonoidAlgebra.basis G ℂ)
  refine ⟨hG_fin, hFD, ?_⟩
  intro _ A _ u hu_ne hu_orth hu_mul Φ
  let S : Set P := {x : P | Φ (u (𝟙 x)) ≠ 0}
  have hS_li : LinearIndependent ℂ (fun x : S => Φ (u (𝟙 x.1))) := by
    rw [linearIndependent_iff']
    intro s c hc y hy
    have hmul0 : (∑ x ∈ s, c x • Φ (u (𝟙 x.1))) * Φ (u (𝟙 y.1)) = 0 := by
      rw [hc, zero_mul]
    rw [Finset.sum_mul, Finset.sum_eq_single_of_mem y hy] at hmul0
    · rw [smul_mul_assoc, ← map_mul, hu_mul, Category.comp_id] at hmul0
      exact (smul_eq_zero.mp hmul0).resolve_right y.2
    · intro x _ hxy
      rw [smul_mul_assoc, ← map_mul, hu_orth x.1 y.1 (fun h => hxy (Subtype.ext h)),
        map_zero, smul_zero]
  have hS_fin : S.Finite := Set.finite_coe_iff.mp hS_li.finite
  have hnot_inj : ¬ Function.Injective Φ := by
    intro hinj
    have : Infinite P := hP_inf.to_subtype
    obtain ⟨x, _, hx⟩ := (Set.infinite_univ.sdiff hS_fin).nonempty
    have hx0 : Φ (u (𝟙 x)) = 0 := not_ne_iff.mp hx
    exact hu_ne x (hinj (by rw [hx0, map_zero]))
  refine ⟨hnot_inj, S, hS_fin, ?_⟩
  intro x y f
  have h1 : Φ (u f) ≠ 0 ↔ x ∈ S := by
    constructor
    · intro hf hx0
      apply hf
      calc
        Φ (u f) = Φ (u (𝟙 x) * u f) := by rw [hu_mul, Category.id_comp]
        _ = 0 := by rw [map_mul, hx0, zero_mul]
    · intro hx hf
      apply hx
      calc
        Φ (u (𝟙 x)) = Φ (u f * u (Groupoid.inv f)) := by rw [hu_mul, Groupoid.comp_inv]
        _ = 0 := by rw [map_mul, hf, zero_mul]
  have h2 : Φ (u f) ≠ 0 ↔ y ∈ S := by
    constructor
    · intro hf hy0
      apply hf
      calc
        Φ (u f) = Φ (u f * u (𝟙 y)) := by rw [hu_mul, Category.comp_id]
        _ = 0 := by rw [map_mul, hy0, mul_zero]
    · intro hy hf
      apply hy
      calc
        Φ (u (𝟙 y)) = Φ (u (Groupoid.inv f) * u f) := by rw [hu_mul, Groupoid.inv_comp]
        _ = 0 := by rw [map_mul, hf, mul_zero]
  exact ⟨h1.symm.trans h2, h1⟩
