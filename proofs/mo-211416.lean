import OMAStatements.S_mo_211416
import Mathlib

open OMA.S_mo_211416 Set Filter
open scoped Topology InnerProductSpace

namespace OMA_Helpers

lemma setup (n : ℕ) (hn : 3 ≤ n) (e : Space n) (he : ‖e‖ = 1)
    (q : Space n → ℂ) (hq : HasCompactSupport q)
    (a : Space n) (ha : inner ℝ a e = 0)
    (hsep : ∀ x ∈ tsupport q, inner ℝ a x < 0) (x₀ : Space n) (hx : q x₀ ≠ 0) :
    ∃ (H : Submodule ℝ (Space n)) (_ : Module.finrank ℝ H = 3) (heH : e ∈ H) (u x : H),
      ‖u‖ = 1 ∧ inner ℝ u (⟨e, heH⟩ : H) = 0 ∧ x ∈ tsupport (Slice q H) ∧
      inner ℝ u x = 0 ∧ (∀ y ∈ tsupport (Slice q H), inner ℝ u y ≤ 0) ∧
      IsCompact (tsupport (Slice q H)) := by
  have hax := hsep x₀ (subset_tsupport _ hx)
  have ha0 : a ≠ 0 := by rintro rfl; simp at hax
  have he0 : e ≠ 0 := by rintro rfl; simp at he
  let S := Submodule.span ℝ ({e, a} : Set (Space n))
  have hW : Sᗮ ≠ ⊥ := by
    intro h
    have h1 := S.finrank_add_finrank_orthogonal
    rw [h, finrank_bot] at h1
    have h2 : Module.finrank ℝ S ≤ 2 := by
      apply (finrank_span_le_card ({e,a} : Set (Space n))).trans
      simpa using (Finset.card_le_two (a := e) (b := a))
    simp [finrank_euclideanSpace] at h1
    omega
  obtain ⟨w₀, hw₀W, hw₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  let p := x₀ - S.starProjection x₀
  have hpW : p ∈ Sᗮ := S.sub_starProjection_mem_orthogonal x₀
  let w := if p = 0 then w₀ else p
  have hwW : w ∈ Sᗮ := by unfold w; split <;> assumption
  have hw : w ≠ 0 := by unfold w; split <;> assumption
  have hew : inner ℝ e w = 0 :=
    Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (by simp)) hwW
  have haw : inner ℝ a w = 0 :=
    Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (by simp)) hwW
  let H := Submodule.span ℝ (Set.range ![e, a, w])
  have hli : LinearIndependent ℝ ![e, a, w] := by
    apply linearIndependent_of_ne_zero_of_inner_eq_zero
    · intro i; fin_cases i <;> simp [he0, ha0, hw]
    · intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | assumption |
        (rw [real_inner_comm]; assumption)
  have hH : Module.finrank ℝ H = 3 := by unfold H; rw [finrank_span_eq_card hli]; simp
  have heH : e ∈ H := Submodule.subset_span ⟨0, rfl⟩
  have haH : a ∈ H := Submodule.subset_span ⟨1, rfl⟩
  have hwH : w ∈ H := Submodule.subset_span ⟨2, rfl⟩
  have hxH : x₀ ∈ H := by
    have hSH : S ≤ H := Submodule.span_le.mpr (by
      intro y hy
      rcases Set.mem_insert_iff.mp hy with rfl | hy
      · exact heH
      · exact (Set.mem_singleton_iff.mp hy).symm ▸ haH)
    have h1 : S.starProjection x₀ ∈ H := hSH (S.starProjection_apply_mem x₀)
    have h2 : p ∈ H := by
      by_cases h : p = 0
      · rw [h]; exact zero_mem _
      · simpa [w, h] using hwH
    simpa [p] using add_mem h2 h1
  have hc : IsCompact (tsupport (Slice q H)) :=
    HasCompactSupport.comp_isClosedEmbedding hq
      H.closed_of_finiteDimensional.isClosedEmbedding_subtypeVal
  have hneg : ∀ y ∈ tsupport (Slice q H), inner ℝ a (y : Space n) < 0 := fun y hy =>
    hsep _ (tsupport_comp_subset_preimage q continuous_subtype_val hy)
  have hxK : (⟨x₀, hxH⟩ : H) ∈ tsupport (Slice q H) := subset_tsupport _ hx
  obtain ⟨x, hxk, hmax⟩ := hc.exists_isMaxOn ⟨_, hxK⟩
    (f := fun y : H => inner ℝ w (y : Space n) / (-inner ℝ a (y : Space n)))
    (ContinuousOn.div (by fun_prop) (by fun_prop)
      (fun y hy => (neg_pos.mpr (hneg y hy)).ne'))
  let m := inner ℝ w (x : Space n) / (-inner ℝ a (x : Space n))
  let v := m • a + w
  have hvH : v ∈ H := add_mem (H.smul_mem _ haH) hwH
  have hv0 : v ≠ 0 := by
    intro h
    have : inner ℝ v w = 0 := by rw [h]; simp
    simp [v, inner_add_left, real_inner_smul_left, haw, hw] at this
  have hle : ∀ y ∈ tsupport (Slice q H), inner ℝ v (y : Space n) ≤ 0 := by
    intro y hy
    have h1 : inner ℝ w (y : Space n) ≤ m * (-inner ℝ a (y : Space n)) :=
      (div_le_iff₀ (neg_pos.mpr (hneg y hy))).mp (hmax hy)
    rw [mul_neg] at h1
    simp only [v, inner_add_left, real_inner_smul_left]
    linarith only [h1]
  have heq : inner ℝ v (x : Space n) = 0 := by
    have h1 : inner ℝ w (x : Space n) = m * (-inner ℝ a (x : Space n)) :=
      (div_eq_iff (neg_pos.mpr (hneg x hxk)).ne').mp rfl
    simp only [v, inner_add_left, real_inner_smul_left, h1, mul_neg, add_neg_cancel]
  refine ⟨H, hH, heH, ‖v‖⁻¹ • ⟨v, hvH⟩, x, ?_, ?_, hxk, ?_, ?_, hc⟩
  · rw [norm_smul]; simp [hv0]
  · change inner ℝ (‖v‖⁻¹ • v) e = 0
    rw [real_inner_smul_left, show inner ℝ v e = 0 by
      unfold v
      rw [inner_add_left, real_inner_smul_left, ha, real_inner_comm, hew]
      ring, mul_zero]
  · change inner ℝ (‖v‖⁻¹ • v) (x : Space n) = 0
    rw [real_inner_smul_left, heq, mul_zero]
  · intro y hy
    change inner ℝ (‖v‖⁻¹ • v) (y : Space n) ≤ 0
    rw [real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (hle y hy)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℂ}

lemma miss (v : E) (hv : ‖v‖ = 1) (s : ℝ)
    (h : ∀ z ∈ tsupport f, inner ℝ v z < s) : radon f v s = 0 := by
  have hz (y : (ℝ ∙ v)ᗮ) : f (s • v + (y : E)) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hy
    have hh := h _ hy
    have ho : inner ℝ v (y : E) = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property
    simp [inner_add_right, real_inner_smul_right, hv, ho] at hh
  simp [radon, hz]

lemma exclude (e u x : E) (he : ‖e‖ = 1) (hu : ‖u‖ = 1)
    (hue : inner ℝ u e = 0) (hx : x ∈ tsupport f) (hux : inner ℝ u x = 0)
    (hle : ∀ y ∈ tsupport f, inner ℝ u y ≤ 0) (hc : IsCompact (tsupport f))
    (δ : ℝ) (hd : 0 < δ) (hr : ∀ v s, InFamily e δ v s → radon f v s = 0)
    (ho : OneSidedSupport f) : False := by
  obtain ⟨R, hR⟩ := hc.isBounded.exists_norm_le
  let B := max R 1
  have hb : 0 < B := one_pos.trans_le (le_max_right _ _)
  let ε := min (δ / 2) (δ / 2 / B)
  have hp : 0 < ε := by positivity
  have hB : ε * B ≤ δ / 2 := (le_div_iff₀ hb).mp (min_le_right _ _)
  have hz : ∀ y, -(δ / 2) < inner ℝ u y → f y = 0 := by
    refine ho u _ hu ⟨ε, hp, ?_⟩
    intro v s hv hvu hs
    by_cases h : δ / 2 < s
    · apply miss v hv
      intro z hz
      have h1 := (real_inner_le_norm (v - u) z).trans
        (mul_le_mul hvu.le ((hR z hz).trans (le_max_left R 1)) (norm_nonneg _) hp.le)
      rw [inner_sub_left] at h1
      linarith only [h1, hle z hz, hB, h]
    apply hr v s
    have hi := abs_real_inner_le_norm (v - u) e
    rw [inner_sub_left, hue, sub_zero, he, mul_one] at hi
    have hi' := hi.trans_lt (hvu.trans_le (show ε ≤ δ / 2 from min_le_left _ _))
    have hi2 := sq_lt_sq.mpr (hi'.trans_le (le_abs_self _))
    have hs2 : s ^ 2 ≤ (δ / 2) ^ 2 :=
      sq_le_sq.mpr ((abs_le.mpr ⟨hs.le, le_of_not_gt h⟩).trans (le_abs_self _))
    exact ⟨hv, by nlinarith only [hi2, hs2]⟩
  have hsub : tsupport f ⊆ {y | inner ℝ u y ≤ -(δ / 2)} := by
    apply closure_minimal _ (isClosed_le (by fun_prop) continuous_const)
    intro y hy
    exact le_of_not_gt (fun h => hy (hz y h))
  have h := hsub hx
  change inner ℝ u x ≤ -(δ / 2) at h
  linarith

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_211416.main := by
  intro n hn e he q _ hq a ha hsep δ hd
  by_cases hq0 : q = 0
  · exact ⟨fun _ => hq0, fun _ _ => hq0⟩
  obtain ⟨x₀, hx₀⟩ : ∃ x, q x ≠ 0 := Function.ne_iff.mp hq0
  obtain ⟨H, hH, heH, u, x, hu, hue, hx, hux, hle, hc⟩ :=
    OMA_Helpers.setup n hn e he q hq a ha hsep x₀ hx₀
  constructor
  · intro hnrm
    exfalso
    have h := hnrm H hH heH u 0 ⟨hu, by rw [hue]; simpa using pow_pos hd 2⟩ x hux 1
    rw [one_smul] at h
    have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (hu.symm ▸ one_ne_zero)
    apply h
    refine ⟨hx, hu0, innerSL ℝ u, (innerSL ℝ u).contDiff, (innerSL ℝ u).hasFDerivAt, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy
    change inner ℝ u y ≤ inner ℝ u x
    rw [hux]
    exact hle y hy
  · intro hr ho
    exact (OMA_Helpers.exclude (⟨e, heH⟩ : H) u x he hu hue hx hux hle hc δ hd
      (hr H hH heH) (ho H hH heH)).elim
